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

/// Create a self-signed certificate.
pub fn self_sign(key: &PrivateKey, template: &Template) -> Result<Certificate> {
    generate(key, None, key.public_key(), template)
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
    if issuer_key.public_key() != issuer.public_key() {
        return Err(Error::Key("private key does not match the CA certificate"));
    }
    if !issuer.extensions().is_ca() {
        return Err(Error::Path("issuer is not a CA"));
    }
    if matches!(template.usage, Usage::Ca { .. }) && issuer.extensions().path_len() == Some(0) {
        return Err(Error::Path("issuer may not issue CA certificates"));
    }
    // Verifiers do not count self-issued certificates against pathLenConstraint.
    if names_are_similar(&template.subject.name, issuer.subject()) {
        return Err(Error::Path("subject must differ from the issuer's subject"));
    }
    let cert = generate(issuer_key, Some(issuer), public_key, template)?;
    check_validity(issuer, cert.not_before())?;
    check_validity(issuer, cert.not_after())?;
    check_issued_by(&cert, issuer)?;
    check_may_certify(issuer, &cert)?;
    Ok(cert)
}

/// Every certificate we release goes through here.
fn generate(
    signer: &PrivateKey,
    issuer: Option<&Certificate>,
    public_key: &PublicKey,
    template: &Template,
) -> Result<Certificate> {
    // Both ends of the period are inclusive.
    if template.not_after.saturating_sub(template.not_before) >= MAX_LIFETIME_DAYS * 86_400 {
        return Err(Error::Lifetime);
    }
    let serial = random_serial()?;
    build(signer, issuer, public_key, template, serial, &mut SysRng)
}

/// 158 random bits, always encoded as a positive 20-octet integer.
fn random_serial() -> Result<SerialNumber> {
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

    let mut extensions =
        encode_subject_extensions(public_key.algorithm(), &template.subject, &template.usage)?;
    let subject_key_id_ext = SubjectKeyIdentifier(OctetString::new(subject_key_id.as_slice())?);
    extensions.push(encode(false, &subject_key_id_ext)?);
    if let Some(key_id) = authority_key_id {
        let authority_key_id_ext = AuthorityKeyIdentifier {
            key_identifier: Some(OctetString::new(key_id)?),
            ..Default::default()
        };
        extensions.push(encode(false, &authority_key_id_ext)?);
    }

    let time = |secs| {
        DateTime::from_unix_duration(Duration::from_secs(secs))
            .map_err(|_| Error::Profile("validity must end by the year 9999"))
    };
    let tbs = TbsCertificate {
        version: Version::V3,
        serial_number,
        signature: Algorithm::MlDsa87.identifier(),
        issuer: issuer
            .map_or(&template.subject.name, Certificate::subject)
            .clone(),
        validity: Validity::new(
            time(template.not_before)?.into(),
            time(template.not_after)?.into(),
        ),
        subject: template.subject.name.clone(),
        subject_public_key_info: public_key.to_spki()?,
        extensions,
    };
    Certificate::from_der(&sign_envelope(&tbs.to_der()?, signer, rng)?)
}
