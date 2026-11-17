//! Certificate creation.

use std::time::Duration;

use der::{DateTime, Encode, Sequence, asn1::OctetString};
use getrandom::SysRng;
use getrandom::rand_core::TryCryptoRng;
use x509_cert::Version;
use x509_cert::ext::Extension;
use x509_cert::ext::pkix::{AuthorityKeyIdentifier, SubjectKeyIdentifier};
use x509_cert::name::Name;
use x509_cert::serial_number::SerialNumber;
use x509_cert::spki::{AlgorithmIdentifierRef, SubjectPublicKeyInfoOwned};
use x509_cert::time::Validity;

use crate::certificate::Certificate;
use crate::encoding::sign_envelope;
use crate::error::{Error, Result};
use crate::extensions::{Usage, encode, encode_subject_extensions};
use crate::key::{Algorithm, PrivateKey, PublicKey};
use crate::name::{Subject, names_are_similar};
use crate::verify::{check_issued_by, check_may_certify, check_validity};

/// The longest validity period we generate, for CAs as well as end entities.
/// Six calendar months last at least 181 days, so this never exceeds them.
pub const MAX_LIFETIME_DAYS: u64 = 180;

/// The largest pathLenConstraint we issue. Every CA certificate that we issue
/// under another CA has one.
pub const MAX_PATH_LEN: u8 = 4;

/// What to put in a new certificate.
#[derive(Clone, Debug)]
pub struct Template {
    /// The subject's names.
    pub subject: Subject,
    /// What the key may be used for.
    pub usage: Usage,
    /// First second of validity, in seconds since the Unix epoch.
    pub not_before: u64,
    /// Last second of validity, in seconds since the Unix epoch.
    pub not_after: u64,
}

/// The subset of `TBSCertificate` that we generate.
#[derive(Sequence)]
struct TbsCertificate<'a> {
    #[asn1(context_specific = "0")]
    version: Version,
    serial_number: SerialNumber,
    signature: AlgorithmIdentifierRef<'a>,
    issuer: Name,
    validity: Validity,
    subject: Name,
    subject_public_key_info: SubjectPublicKeyInfoOwned,
    #[asn1(context_specific = "3")]
    extensions: Vec<Extension>,
}

/// The parts of a certificate that the issuer decides.
pub(crate) struct IssuerFields<'a> {
    pub serial_number: SerialNumber,
    pub algorithm: AlgorithmIdentifierRef<'a>,
    pub name: Name,
    /// Appended to the extensions that follow from the template.
    pub extensions: Vec<Extension>,
}

/// Create a self-signed certificate.
pub fn self_sign(key: &PrivateKey, template: &Template) -> Result<Certificate> {
    let serial = random_serial()?;
    build(key, None, key.public_key(), template, serial, &mut SysRng)
}

/// Issue a certificate for `public_key` under the CA `issuer`.
///
/// The caller is responsible for checking that the holder of `public_key` is
/// entitled to the subject and usage in `template`.
pub fn issue(
    issuer_key: &PrivateKey,
    issuer: &Certificate,
    public_key: &PublicKey,
    template: &Template,
) -> Result<Certificate> {
    if issuer.extensions().mtc_ca.is_some() {
        return Err(Error::Mtc(
            "a Merkle Tree CA must not sign certificates directly",
        ));
    }
    check_issuer(issuer_key, issuer, template)?;
    let serial = random_serial()?;
    let cert = build(
        issuer_key,
        Some(issuer),
        public_key,
        template,
        serial,
        &mut SysRng,
    )?;
    check_terms(issuer, &cert)?;
    check_issued_by(&cert, issuer, &[])?;
    Ok(cert)
}

pub(crate) fn check_issuer(
    issuer_key: &PrivateKey,
    issuer: &Certificate,
    template: &Template,
) -> Result<()> {
    if issuer_key.public_key() != issuer.public_key() {
        return Err(Error::Key("private key does not match the CA certificate"));
    }
    if !issuer.extensions().is_ca() {
        return Err(Error::Path("issuer is not a CA"));
    }
    if let Usage::Ca { path_len } = template.usage {
        check_path_len(path_len, issuer.extensions().path_len())?;
    }
    // Verifiers do not count self-issued certificates against pathLenConstraint.
    if names_are_similar(&template.subject.name, issuer.subject()) {
        return Err(Error::Path("subject must differ from the issuer's subject"));
    }
    Ok(())
}

fn check_path_len(path_len: Option<u8>, issuer_path_len: Option<u8>) -> Result<()> {
    match issuer_path_len {
        Some(0) => Err(Error::Path("issuer may not issue CA certificates")),
        Some(limit) if path_len.is_none_or(|len| len >= limit) => {
            Err(Error::Path("path length must be below the issuer's"))
        }
        _ if path_len.is_none_or(|len| len > MAX_PATH_LEN) => Err(Error::PathLen),
        _ => Ok(()),
    }
}

/// Check that `cert` stays within its issuer's validity and purposes.
pub(crate) fn check_terms(issuer: &Certificate, cert: &Certificate) -> Result<()> {
    check_validity(issuer, cert.not_before())?;
    check_validity(issuer, cert.not_after())?;
    check_may_certify(issuer, cert)
}

/// 158 random bits, always encoded as a positive 20-octet integer.
pub(crate) fn random_serial() -> Result<SerialNumber> {
    let mut bytes = [0; 20];
    getrandom::fill(&mut bytes)?;
    bytes[0] = (bytes[0] & 0x7f) | 0x40;
    Ok(SerialNumber::new(&bytes)?)
}

/// Encode and sign a certificate, then parse it back so that we never emit one
/// that our own profile check rejects. `issuer` is `None` when self-signing.
pub(crate) fn build(
    signer: &PrivateKey,
    issuer: Option<&Certificate>,
    public_key: &PublicKey,
    template: &Template,
    serial_number: SerialNumber,
    rng: &mut impl TryCryptoRng,
) -> Result<Certificate> {
    let subject_key_id = public_key.key_id();
    let authority_key_id = match (issuer, &template.usage) {
        (Some(issuer), _) => issuer.extensions().subject_key_id(),
        (None, Usage::EndEntity { .. }) => Some(subject_key_id.as_slice()),
        (None, Usage::Ca { .. }) => None,
    };
    let issuer = IssuerFields {
        serial_number,
        algorithm: Algorithm::MlDsa87.identifier(),
        name: (issuer.map_or(&template.subject.name, Certificate::subject)).clone(),
        extensions: key_id_extensions(&subject_key_id, authority_key_id)?,
    };
    let tbs = encode_tbs(template, public_key, issuer)?;
    Certificate::from_der(&sign_envelope(&tbs, signer, rng)?)
}

pub(crate) fn key_id_extensions(
    subject: &[u8],
    authority: Option<&[u8]>,
) -> Result<Vec<Extension>> {
    let subject = SubjectKeyIdentifier(OctetString::new(subject)?);
    let mut extensions = vec![encode(false, &subject)?];
    if let Some(key_id) = authority {
        let authority = AuthorityKeyIdentifier {
            key_identifier: Some(OctetString::new(key_id)?),
            ..Default::default()
        };
        extensions.push(encode(false, &authority)?);
    }
    Ok(extensions)
}

/// Every certificate we generate is encoded here.
pub(crate) fn encode_tbs(
    template: &Template,
    public_key: &PublicKey,
    issuer: IssuerFields<'_>,
) -> Result<Vec<u8>> {
    // Both ends of the period are inclusive.
    if template.not_after.saturating_sub(template.not_before) >= MAX_LIFETIME_DAYS * 86_400 {
        return Err(Error::Lifetime);
    }
    let mut extensions =
        encode_subject_extensions(public_key.algorithm(), &template.subject, &template.usage)?;
    extensions.extend(issuer.extensions);

    let time = |secs| {
        DateTime::from_unix_duration(Duration::from_secs(secs))
            .map_err(|_| Error::Profile("validity must end by the year 9999"))
    };
    let tbs = TbsCertificate {
        version: Version::V3,
        serial_number: issuer.serial_number,
        signature: issuer.algorithm,
        issuer: issuer.name,
        validity: Validity::new(
            time(template.not_before)?.into(),
            time(template.not_after)?.into(),
        ),
        subject: template.subject.name.clone(),
        subject_public_key_info: public_key.to_spki()?,
        extensions,
    };
    Ok(tbs.to_der()?)
}
