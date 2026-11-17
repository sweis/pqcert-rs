//! PKCS #10 certificate signing requests (RFC 2986).

use der::Encode;
use der::oid::AssociatedOid;
use getrandom::SysRng;
use getrandom::rand_core::TryCryptoRng;
use x509_cert::ext::Extension;
use x509_cert::request::{CertReq, CertReqInfo, ExtensionReq, Version};

use crate::encoding::{decode_canonical, decode_one, encode_pem, sign_envelope, verify_envelope};
use crate::error::{Error, Result, ensure};
use crate::extensions::{Extensions, Usage, encode_subject_extensions};
use crate::key::{PrivateKey, PublicKey};
use crate::name::{AltName, Subject, check_name};

/// A certificate request whose self-signature has been verified.
///
/// The signature proves possession of the key, not ownership of the subject.
#[derive(Clone, Debug)]
pub struct Request {
    der: Vec<u8>,
    info: CertReqInfo,
    public_key: PublicKey,
}

impl Request {
    /// PEM label of a certificate request.
    pub const PEM_LABEL: &str = "CERTIFICATE REQUEST";

    /// Create a request. Only ML-DSA-87 keys can sign one.
    pub fn new(key: &PrivateKey, subject: &Subject, usage: &Usage) -> Result<Self> {
        Self::new_with_rng(key, subject, usage, &mut SysRng)
    }

    pub(crate) fn new_with_rng(
        key: &PrivateKey,
        subject: &Subject,
        usage: &Usage,
        rng: &mut impl TryCryptoRng,
    ) -> Result<Self> {
        let algorithm = key.public_key().algorithm();
        let extensions = encode_subject_extensions(algorithm, subject, usage)?;
        let info = CertReqInfo {
            version: Version::V1,
            subject: subject.name.clone(),
            public_key: key.public_key().to_spki()?,
            attributes: vec![ExtensionReq(extensions).try_into()?].try_into()?,
        };
        let request = Self::from_der(&sign_envelope(&info.to_der()?, key, rng)?)?;
        request.subject()?;
        Ok(request)
    }

    /// Parse a request from DER and verify its signature.
    pub fn from_der(der: &[u8]) -> Result<Self> {
        let CertReq { info, .. } = decode_canonical(der)?;
        let public_key = PublicKey::from_spki(&info.public_key)?;
        verify_envelope(der, &public_key)?;
        Ok(Self {
            der: der.to_vec(),
            info,
            public_key,
        })
    }

    /// Parse a request from PEM or DER and verify its signature.
    pub fn parse(input: &[u8]) -> Result<Self> {
        Self::from_der(&decode_one(input, Self::PEM_LABEL)?)
    }

    /// The DER encoding.
    pub fn as_der(&self) -> &[u8] {
        &self.der
    }

    /// The PEM encoding.
    pub fn to_pem(&self) -> Result<String> {
        encode_pem(Self::PEM_LABEL, &self.der)
    }

    /// The requested subject, if it is one that we can issue. A CA must check
    /// that the requester is entitled to it.
    pub fn subject(&self) -> Result<Subject> {
        let name = self.info.subject.clone();
        check_name(&name)?;
        let alt_names = requested_alt_names(&requested_extensions(&self.info)?)?;
        ensure(
            !name.is_empty() || !alt_names.is_empty(),
            "a request needs a subject or an alternative name",
        )?;
        Ok(Subject { name, alt_names })
    }

    /// The requester's public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public_key
    }
}

/// Decode the extensionRequest attribute. Other attributes are ignored.
pub fn requested_extensions(info: &CertReqInfo) -> Result<Extensions> {
    let values: Vec<_> = (info.attributes.iter())
        .filter(|attribute| attribute.oid == ExtensionReq::OID)
        .flat_map(|attribute| attribute.values.iter())
        .collect();
    match values.as_slice() {
        [] => Ok(Extensions::default()),
        [value] => Extensions::decode(&decode_canonical::<Vec<Extension>>(&value.to_der()?)?),
        _ => Err(Error::Profile("more than one extensionRequest")),
    }
}

fn requested_alt_names(extensions: &Extensions) -> Result<Vec<AltName>> {
    let names = extensions
        .subject_alt_name
        .iter()
        .flat_map(|san| &san.value.0);
    names
        .map(|name| {
            AltName::from_general_name(name)?.ok_or(Error::Profile(
                "only DNS, IP, email and URI alternative names can be requested",
            ))
        })
        .collect()
}
