//! The CNSA 2.0 certificate profile (draft-jenkins-cnsa2-pkix-profile-07) and
//! the RFC 5280 requirements it builds on. Section numbers refer to the draft.

use der::asn1::ObjectIdentifier;
use der::flagset::FlagSet;
use der::oid::db::rfc5280;
use der::referenced::OwnedToRef;
use x509_cert::Version;
use x509_cert::ext::pkix::{KeyUsages, name::GeneralName};

use crate::error::{Error, Result, ensure};
use crate::extensions::{Decoded, Extensions, all_distinct};
use crate::key::{Algorithm, SIGNATURE_LEN};
use crate::name::{AltName, check_name};

/// Extensions that restrict which paths are valid. We do not implement them,
/// so we fail closed whether or not they are marked critical.
const UNSUPPORTED_CONSTRAINTS: [ObjectIdentifier; 4] = [
    rfc5280::ID_CE_NAME_CONSTRAINTS,
    rfc5280::ID_CE_POLICY_CONSTRAINTS,
    rfc5280::ID_CE_POLICY_MAPPINGS,
    rfc5280::ID_CE_INHIBIT_ANY_POLICY,
];

/// Purposes that RFC 5280 section 4.2.1.12 does not list as consistent with
/// keyEncipherment.
const SIGNING_PURPOSES: [ObjectIdentifier; 4] = [
    rfc5280::ID_KP_CLIENT_AUTH,
    rfc5280::ID_KP_CODE_SIGNING,
    rfc5280::ID_KP_TIME_STAMPING,
    rfc5280::ID_KP_OCSP_SIGNING,
];

/// Check everything about a certificate that does not depend on its issuer or
/// the current time.
pub(crate) fn check(
    cert: &x509_cert::Certificate,
    algorithm: Algorithm,
    extensions: &Extensions,
) -> Result<()> {
    check_base_fields(cert)?;
    check_common_extensions(cert, extensions)?;
    if extensions.is_ca() {
        check_ca(cert, algorithm, extensions)
    } else {
        check_end_entity(algorithm, extensions)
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

/// Section 6 and RFC 5280 section 4.1.
fn check_base_fields(cert: &x509_cert::Certificate) -> Result<()> {
    let tbs = cert.tbs_certificate();
    ensure(tbs.version() == Version::V3, "version must be 3")?;
    Algorithm::require_signature(cert.signature_algorithm().owned_to_ref())?;
    Algorithm::require_signature(tbs.signature().owned_to_ref())?;
    ensure(
        cert.signature().as_bytes().map(<[u8]>::len) == Some(SIGNATURE_LEN),
        "signature has the wrong length",
    )?;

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
    check_name(tbs.issuer())?;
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
        name => AltName::from_general_name(name).map(drop),
    })
}

/// Sections 7.1 and 7.2.
fn check_ca(
    cert: &x509_cert::Certificate,
    algorithm: Algorithm,
    extensions: &Extensions,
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
        require_authority_key_id(extensions)
    }
}

/// Section 7.3.
fn check_end_entity(algorithm: Algorithm, extensions: &Extensions) -> Result<()> {
    ensure(
        extensions.path_len().is_none(),
        "pathLenConstraint is only allowed in CA certificates",
    )?;
    require_authority_key_id(extensions)?;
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

fn require_authority_key_id(extensions: &Extensions) -> Result<()> {
    ensure(
        extensions.authority_key_id.is_some(),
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
