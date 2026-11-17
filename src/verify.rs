//! Certification path validation: the parts of RFC 5280 section 6.1 that apply
//! to certificates without name or policy constraints.

use std::collections::BTreeSet;

use der::oid::db::rfc5280::ANY_EXTENDED_KEY_USAGE;
use x509_cert::ext::pkix::{KeyUsage, name::GeneralName};

use crate::certificate::Certificate;
use crate::encoding::verify_envelope;
use crate::error::{Error, Result};
use crate::extensions::{Decoded, all_distinct};
use crate::mtc::{TrustedSubtree, verify_proof};

/// The maximum number of certificates in a chain.
pub const MAX_CHAIN_LEN: usize = 8;

/// Verify that `chain` leads to one of `anchors` at time `now` (seconds since
/// the Unix epoch), and return that anchor. Anchors are self-signed
/// certificates or Merkle Tree CAs.
///
/// `chain` starts with the target certificate, and each certificate is issued
/// by the next one. The anchor itself may be included at the end.
///
/// Revocation is not checked. The caller must check that the target's names
/// and extended key usage are the ones it expects.
pub fn verify_chain<'a>(
    chain: &[Certificate],
    anchors: &'a [Certificate],
    now: u64,
) -> Result<&'a Certificate> {
    verify_chain_with_subtrees(chain, anchors, &[], now)
}

/// Like [`verify_chain`], but also accept landmark-relative Merkle Tree
/// Certificates that are proven against one of the trusted `subtrees`.
pub fn verify_chain_with_subtrees<'a>(
    chain: &[Certificate],
    anchors: &'a [Certificate],
    subtrees: &[TrustedSubtree],
    now: u64,
) -> Result<&'a Certificate> {
    let [below_last @ .., last] = chain else {
        return Err(Error::Path("chain is empty"));
    };
    if chain.len() > MAX_CHAIN_LEN {
        return Err(Error::Path("chain is too long"));
    }
    if !all_distinct(chain.iter().map(Certificate::as_der)) {
        return Err(Error::Path("certificate appears more than once"));
    }

    let mut result = Err(Error::Path("no trust anchor matches the issuer"));
    let is_mtc_ca = last.extensions().mtc_ca.is_some();
    let candidates = anchors.iter();
    for anchor in candidates.filter(|a| a.subject() == last.issuer() || (is_mtc_ca && *a == last)) {
        let path = if anchor == last { below_last } else { chain };
        result = verify_path(path, anchor, subtrees, now).map(|()| anchor);
        if result.is_ok() {
            break;
        }
    }
    result
}

/// `path` runs from the target up to, but not including, `anchor`.
fn verify_path(
    path: &[Certificate],
    anchor: &Certificate,
    subtrees: &[TrustedSubtree],
    now: u64,
) -> Result<()> {
    // The certificate of a Merkle Tree CA is unsigned.
    if anchor.extensions().mtc_ca.is_none() {
        if anchor.issuer() != anchor.subject() {
            return Err(Error::Path("trust anchor is not self-signed"));
        }
        check_issued_by(anchor, anchor, subtrees)?;
    }
    check_validity(anchor, now)?;
    let [target, intermediates @ ..] = path else {
        return Ok(());
    };

    check_may_certify(anchor, target)?;
    let mut issuer = anchor;
    let mut max_path_len = anchor.extensions().path_len();
    for cert in intermediates.iter().rev() {
        check_issued_by(cert, issuer, subtrees)?;
        check_validity(cert, now)?;
        check_may_certify(cert, target)?;
        if cert.issuer() != cert.subject() {
            max_path_len = match max_path_len {
                Some(0) => return Err(Error::Path("pathLenConstraint exceeded")),
                other => other.map(|n: u8| n.saturating_sub(1)),
            };
        }
        max_path_len = match (max_path_len, cert.extensions().path_len()) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        issuer = cert;
    }
    check_issued_by(target, issuer, subtrees)?;
    check_validity(target, now)
}

/// Check that the names and key identifiers chain and that the signature or
/// Merkle tree proof verifies.
pub(crate) fn check_issued_by(
    cert: &Certificate,
    issuer: &Certificate,
    subtrees: &[TrustedSubtree],
) -> Result<()> {
    if cert.issuer() != issuer.subject() {
        return Err(Error::Path("issuer name does not match"));
    }
    let authority = cert.extensions().authority_key_id();
    let key_ids_match = match (authority, issuer.extensions().subject_key_id()) {
        (Some(authority), Some(subject)) => authority == subject,
        // Only these may omit either identifier.
        _ => cert == issuer || cert.mtc_proof().is_some(),
    };
    if !key_ids_match {
        return Err(Error::Path("key identifiers do not match"));
    }
    if !authority_cert_matches(cert, issuer) {
        return Err(Error::Path("authority issuer and serial do not match"));
    }
    match &issuer.extensions().mtc_ca {
        Some(mtc_ca) => verify_proof(cert, issuer, &mtc_ca.value, subtrees),
        None => verify_envelope(cert.as_der(), issuer.public_key()),
    }
}

/// The authority key identifier may also pin the issuer's own issuer and serial.
fn authority_cert_matches(cert: &Certificate, issuer: &Certificate) -> bool {
    let Some(Decoded { value: aki, .. }) = &cert.extensions().authority_key_id else {
        return true;
    };
    let serial = issuer.as_x509().tbs_certificate().serial_number();
    let name = GeneralName::DirectoryName(issuer.issuer().clone());
    (aki.authority_cert_serial_number.iter()).all(|s| s == serial)
        && (aki.authority_cert_issuer.iter()).all(|names| names.contains(&name))
}

/// Check that `ca` is a CA and allows the purposes of `target`, a certificate
/// anywhere below it. RFC 5280 does not define extendedKeyUsage as a constraint
/// on a CA, but technically constrained CAs rely on it.
pub(crate) fn check_may_certify(ca: &Certificate, target: &Certificate) -> Result<()> {
    // The profile guarantees that every CA certificate asserts keyCertSign.
    if !ca.extensions().is_ca() {
        return Err(Error::Path("issuer is not a CA"));
    }
    let Some(allowed) = ca.extensions().purposes() else {
        return Ok(());
    };
    let allowed: BTreeSet<_> = allowed.iter().collect();
    // Only a CA may omit extendedKeyUsage. It may then sign for any purpose,
    // unless keyUsage limits it to certificates and CRLs.
    let signs = |usage: &Decoded<KeyUsage>| {
        usage.value.digital_signature() || usage.value.non_repudiation()
    };
    let purposes = match target.extensions().purposes() {
        Some(purposes) => purposes,
        None if target.extensions().key_usage.iter().any(signs) => &[ANY_EXTENDED_KEY_USAGE],
        None => &[],
    };
    if allowed.contains(&ANY_EXTENDED_KEY_USAGE) || purposes.iter().all(|p| allowed.contains(p)) {
        Ok(())
    } else {
        Err(Error::Path("purpose is not allowed by an issuing CA"))
    }
}

pub(crate) fn check_validity(cert: &Certificate, now: u64) -> Result<()> {
    if (cert.not_before()..=cert.not_after()).contains(&now) {
        return Ok(());
    }
    let validity = cert.as_x509().tbs_certificate().validity();
    Err(Error::Validity {
        subject: cert.subject().to_string(),
        not_before: validity.not_before.to_date_time(),
        not_after: validity.not_after.to_date_time(),
    })
}
