//! The CNSA 2.0 certificate profile (draft-jenkins-cnsa2-pkix-profile-07) and
//! the RFC 5280 requirements it builds on. Section numbers refer to the draft.

use der::asn1::ObjectIdentifier;
use der::flagset::FlagSet;
use der::oid::db::rfc5280;
use der::referenced::OwnedToRef;
use x509_cert::Version;
use x509_cert::ext::pkix::{KeyUsages, name::GeneralName};

use crate::encoding::check_oid;
use crate::error::{Error, Result, ensure};
use crate::extensions::{Decoded, Extensions, all_distinct};
use crate::key::{Algorithm, SIGNATURE_LEN};
use crate::mtc::{ID_ALG_MTC_PROOF, ID_ALG_UNSIGNED, Proof, TrustAnchorId, unsigned_issuer};
use crate::name::{AltName, check_name};

/// Extensions that restrict which paths are valid. We do not implement them,
/// so we fail closed whether or not they are marked critical.
const UNSUPPORTED_CONSTRAINTS: [ObjectIdentifier; 9] = [
    rfc5280::ID_CE_NAME_CONSTRAINTS,
    rfc5280::ID_CE_POLICY_CONSTRAINTS,
    rfc5280::ID_CE_POLICY_MAPPINGS,
    rfc5280::ID_CE_INHIBIT_ANY_POLICY,
    // IP address and AS number delegation (RFC 3779 and RFC 8360)
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.7"),
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.8"),
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.28"),
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.29"),
    // RFC 3820 proxyCertInfo
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.14"),
];

/// Purposes that RFC 5280 section 4.2.1.12 does not list as consistent with
/// keyEncipherment.
const SIGNING_PURPOSES: [ObjectIdentifier; 4] = [
    rfc5280::ID_KP_CLIENT_AUTH,
    rfc5280::ID_KP_CODE_SIGNING,
    rfc5280::ID_KP_TIME_STAMPING,
    rfc5280::ID_KP_OCSP_SIGNING,
];

/// How a certificate is authenticated.
enum Authentication {
    Signature,
    MtcProof(Proof),
    /// Only for the trust anchor certificate of a Merkle Tree CA.
    Unsigned,
}

/// Check everything about a certificate that does not depend on its issuer or
/// the current time. Returns the proof of a Merkle Tree Certificate.
pub(crate) fn check(
    cert: &x509_cert::Certificate,
    algorithm: Algorithm,
    extensions: &Extensions,
) -> Result<Option<Proof>> {
    ensure(
        cert.tbs_certificate().version() == Version::V3,
        "version must be 3",
    )?;
    let authentication = check_signature_fields(cert, extensions)?;
    check_base_fields(cert, &authentication)?;
    check_common_extensions(cert, extensions)?;
    if extensions.is_ca() {
        check_ca(cert, algorithm, extensions, &authentication)?;
    } else {
        check_end_entity(algorithm, extensions, &authentication)?;
    }
    Ok(match authentication {
        Authentication::MtcProof(proof) => Some(proof),
        _ => None,
    })
}

/// Sections 6.1 and 6.2, or the equivalent rules for Merkle Tree Certificates.
fn check_signature_fields(
    cert: &x509_cert::Certificate,
    extensions: &Extensions,
) -> Result<Authentication> {
    let tbs = cert.tbs_certificate();
    let (algorithm, signature) = (cert.signature_algorithm(), cert.signature().as_bytes());
    let check_identifiers = || {
        ensure(
            algorithm.parameters.is_none() && algorithm == tbs.signature(),
            "signature algorithms must match and have no parameters",
        )
    };
    match (algorithm.oid, &extensions.mtc_ca) {
        (ID_ALG_UNSIGNED, Some(mtc_ca)) => {
            check_identifiers()?;
            ensure(signature == Some(&[]), "signature must be empty")?;
            ensure(
                mtc_ca.critical && extensions.is_ca(),
                "the Merkle Tree CA extension must be critical and in a CA certificate",
            )?;
            mtc_ca.value.check()?;
            TrustAnchorId::from_name(tbs.subject())?;
            Ok(Authentication::Unsigned)
        }
        // A conventional CA must not be able to opt its relying parties into SHA-256.
        (_, Some(_)) => Err(Error::Mtc("a Merkle Tree CA certificate must be unsigned")),
        (ID_ALG_MTC_PROOF, None) => {
            check_identifiers()?;
            TrustAnchorId::from_name(tbs.issuer())?;
            // Self-issued CAs would escape pathLenConstraint (MTC draft section 12.9).
            ensure(
                tbs.issuer() != tbs.subject(),
                "a Merkle Tree Certificate must not be self-issued",
            )?;
            let signature = signature.ok_or(Error::Mtc("proof is not a whole number of bytes"))?;
            Proof::decode(tbs, signature).map(Authentication::MtcProof)
        }
        (_, None) => {
            Algorithm::require_signature(algorithm.owned_to_ref())?;
            Algorithm::require_signature(tbs.signature().owned_to_ref())?;
            ensure(
                signature.map(<[u8]>::len) == Some(SIGNATURE_LEN),
                "signature has the wrong length",
            )?;
            Ok(Authentication::Signature)
        }
    }
}

/// Whether the certificate presents itself as self-signed. Path validation
/// checks the signature.
fn claims_self_signed(cert: &x509_cert::Certificate, extensions: &Extensions) -> bool {
    let tbs = cert.tbs_certificate();
    let authority = extensions.authority_key_id();
    tbs.issuer() == tbs.subject()
        && (authority.is_none() || authority == extensions.subject_key_id())
}

/// RFC 5280 section 4.1.
fn check_base_fields(cert: &x509_cert::Certificate, authentication: &Authentication) -> Result<()> {
    let tbs = cert.tbs_certificate();
    let serial = tbs.serial_number().as_bytes();
    ensure(
        serial.first().is_some_and(|&byte| byte < 0x80) && serial != [0],
        "serial number must be positive",
    )?;
    ensure(serial.len() <= 20, "serial number is longer than 20 octets")?;

    let validity = tbs.validity();
    ensure(
        validity.not_before.to_unix_duration() <= validity.not_after.to_unix_duration(),
        "notBefore is after notAfter",
    )?;
    ensure(!tbs.issuer().is_empty(), "issuer must not be empty")?;
    if !matches!(authentication, Authentication::Unsigned) || *tbs.issuer() != unsigned_issuer()? {
        check_name(tbs.issuer())?;
    }
    check_name(tbs.subject())?;
    ensure(
        tbs.issuer_unique_id().is_none() && tbs.subject_unique_id().is_none(),
        "unique identifiers must not be present",
    )
}

fn check_common_extensions(cert: &x509_cert::Certificate, extensions: &Extensions) -> Result<()> {
    for ext in &extensions.other {
        if ext.critical || UNSUPPORTED_CONSTRAINTS.contains(&ext.extn_id) {
            return Err(Error::UnsupportedExtension(ext.extn_id));
        }
    }
    ensure(
        !is_critical(&extensions.subject_key_id) && !is_critical(&extensions.authority_key_id),
        "key identifiers must not be critical",
    )?;
    if let Some(Decoded { value: aki, .. }) = &extensions.authority_key_id {
        ensure(
            aki.key_identifier.is_some(),
            "authorityKeyIdentifier must have a keyIdentifier",
        )?;
        ensure(
            aki.authority_cert_issuer.is_some() == aki.authority_cert_serial_number.is_some(),
            "authorityCertIssuer and authorityCertSerialNumber must appear together",
        )?;
        match aki.authority_cert_issuer.as_deref() {
            None => {}
            Some([GeneralName::DirectoryName(name)]) if *name == unsigned_issuer()? => {}
            Some([GeneralName::DirectoryName(name)]) if !name.is_empty() => check_name(name)?,
            Some(_) => {
                return Err(Error::Profile(
                    "authorityCertIssuer must be one non-empty directoryName",
                ));
            }
        }
    }
    ensure(
        extensions.purposes().is_none_or(|p| !p.is_empty()),
        "extendedKeyUsage must not be empty",
    )?;
    if let Some(policies) = &extensions.policies {
        ensure(
            !policies.critical,
            "certificatePolicies must not be critical",
        )?;
        ensure(
            !policies.value.0.is_empty(),
            "certificatePolicies must not be empty",
        )?;
        let oids = policies.value.0.iter().map(|p| p.policy_identifier);
        ensure(all_distinct(oids), "duplicate certificate policy")?;
    }
    ensure(
        !cert.tbs_certificate().subject().is_empty() || is_critical(&extensions.subject_alt_name),
        "an empty subject requires a critical subjectAltName",
    )?;
    match &extensions.subject_alt_name {
        Some(alt_names) => check_alt_names(&alt_names.value.0),
        None => Ok(()),
    }
}

fn check_alt_names(names: &[GeneralName]) -> Result<()> {
    ensure(!names.is_empty(), "subjectAltName must not be empty")?;
    names.iter().try_for_each(|name| match name {
        GeneralName::DirectoryName(name) => {
            ensure(!name.is_empty(), "empty directoryName in subjectAltName")?;
            check_name(name)
        }
        GeneralName::RegisteredId(oid) => check_oid(oid),
        name => AltName::from_general_name(name).map(drop),
    })
}

/// Sections 7.1 and 7.2.
fn check_ca(
    cert: &x509_cert::Certificate,
    algorithm: Algorithm,
    extensions: &Extensions,
    authentication: &Authentication,
) -> Result<()> {
    ensure(
        algorithm == Algorithm::MlDsa87,
        "a CA key must be ML-DSA-87",
    )?;
    ensure(
        !cert.tbs_certificate().subject().is_empty(),
        "a CA subject must not be empty",
    )?;
    ensure(
        is_critical(&extensions.basic_constraints),
        "basicConstraints must be critical in a CA certificate",
    )?;
    if matches!(authentication, Authentication::Unsigned) {
        // MTC draft section 5.5 only requires keyCertSign.
        let optional = KeyUsages::CRLSign | KeyUsages::DigitalSignature | KeyUsages::NonRepudiation;
        return check_key_usage(extensions, KeyUsages::KeyCertSign.into(), optional);
    }
    ensure(
        extensions.subject_key_id.is_some(),
        "a CA certificate must have a subjectKeyIdentifier",
    )?;
    check_key_usage(
        extensions,
        KeyUsages::KeyCertSign | KeyUsages::CRLSign,
        KeyUsages::DigitalSignature | KeyUsages::NonRepudiation,
    )?;
    if claims_self_signed(cert, extensions) {
        ensure(
            extensions.path_len().is_none(),
            "a self-signed CA certificate must not have a pathLenConstraint",
        )
    } else {
        require_authority_key_id(extensions, authentication)
    }
}

/// Section 7.3.
fn check_end_entity(
    algorithm: Algorithm,
    extensions: &Extensions,
    authentication: &Authentication,
) -> Result<()> {
    ensure(
        extensions.path_len().is_none(),
        "pathLenConstraint is only allowed in CA certificates",
    )?;
    require_authority_key_id(extensions, authentication)?;
    let (required, optional) = match algorithm {
        Algorithm::MlDsa87 => (
            KeyUsages::DigitalSignature,
            KeyUsages::NonRepudiation.into(),
        ),
        Algorithm::MlKem1024 => (KeyUsages::KeyEncipherment, FlagSet::default()),
    };
    check_key_usage(extensions, required.into(), optional)?;

    let purposes = extensions.purposes().ok_or(Error::Profile(
        "an end-entity certificate must have extendedKeyUsage",
    ))?;
    ensure(
        !purposes.contains(&rfc5280::ANY_EXTENDED_KEY_USAGE),
        "anyExtendedKeyUsage must not be asserted",
    )?;
    ensure(
        algorithm == Algorithm::MlDsa87 || !purposes.iter().any(|p| SIGNING_PURPOSES.contains(p)),
        "extendedKeyUsage is inconsistent with keyEncipherment",
    )
}

/// The issuer name of a Merkle Tree Certificate already identifies the key.
fn require_authority_key_id(
    extensions: &Extensions,
    authentication: &Authentication,
) -> Result<()> {
    ensure(
        extensions.authority_key_id.is_some()
            || matches!(authentication, Authentication::MtcProof(_)),
        "authorityKeyIdentifier must be present",
    )
}

fn check_key_usage(
    extensions: &Extensions,
    required: FlagSet<KeyUsages>,
    optional: FlagSet<KeyUsages>,
) -> Result<()> {
    let key_usage = extensions
        .key_usage
        .as_ref()
        .ok_or(Error::Profile("keyUsage must be present"))?;
    ensure(key_usage.critical, "keyUsage must be critical")?;
    ensure(
        key_usage.value.0.contains(required),
        "keyUsage lacks a required bit",
    )?;
    ensure(
        (required | optional).contains(key_usage.value.0),
        "keyUsage has a forbidden bit",
    )
}

fn is_critical<T>(extension: &Option<Decoded<T>>) -> bool {
    extension.as_ref().is_some_and(|ext| ext.critical)
}
