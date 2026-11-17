//! Certificates that conform to the CNSA 2.0 profile.

use x509_cert::name::Name;

use crate::encoding::{decode_canonical, decode_labeled, decode_one, encode_pem};
use crate::error::Result;
use crate::extensions::Extensions;
use crate::key::PublicKey;
use crate::mtc::Proof;
use crate::profile;

/// A certificate that is canonical DER and conforms to the CNSA 2.0 profile,
/// or a Merkle Tree Certificate that follows it where possible (see
/// [`Certificate::is_cnsa2`]).
///
/// Its signature has not been checked. Use [`crate::verify_chain`] for that.
#[derive(Clone, Debug)]
pub struct Certificate {
    der: Vec<u8>,
    inner: x509_cert::Certificate,
    public_key: PublicKey,
    extensions: Extensions,
    mtc_proof: Option<Proof>,
}

impl Certificate {
    /// PEM label of a certificate.
    pub const PEM_LABEL: &str = "CERTIFICATE";

    /// Parse a certificate from DER and check it against the profile.
    pub fn from_der(der: &[u8]) -> Result<Self> {
        let inner: x509_cert::Certificate = decode_canonical(der)?;
        let tbs = inner.tbs_certificate();
        let public_key = PublicKey::from_spki(tbs.subject_public_key_info())?;
        let extensions = Extensions::decode(tbs.extensions().map_or(&[], Vec::as_slice))?;
        let mtc_proof = profile::check(&inner, public_key.algorithm(), &extensions)?;
        Ok(Self {
            der: der.to_vec(),
            inner,
            public_key,
            extensions,
            mtc_proof,
        })
    }

    /// Parse exactly one certificate from PEM or DER.
    pub fn parse(input: &[u8]) -> Result<Self> {
        Self::from_der(&decode_one(input, Self::PEM_LABEL)?)
    }

    /// Parse one or more certificates from a PEM bundle or DER.
    pub fn parse_all(input: &[u8]) -> Result<Vec<Self>> {
        let blocks = decode_labeled(input, Self::PEM_LABEL)?;
        blocks.iter().map(|der| Self::from_der(der)).collect()
    }

    /// The DER encoding.
    pub fn as_der(&self) -> &[u8] {
        &self.der
    }

    /// The PEM encoding.
    pub fn to_pem(&self) -> Result<String> {
        encode_pem(Self::PEM_LABEL, &self.der)
    }

    /// The subject's distinguished name.
    pub fn subject(&self) -> &Name {
        self.inner.tbs_certificate().subject()
    }

    /// The issuer's distinguished name.
    pub fn issuer(&self) -> &Name {
        self.inner.tbs_certificate().issuer()
    }

    /// The subject's public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public_key
    }

    /// The decoded extensions.
    pub fn extensions(&self) -> &Extensions {
        &self.extensions
    }

    /// The proof of a Merkle Tree Certificate.
    pub fn mtc_proof(&self) -> Option<&Proof> {
        self.mtc_proof.as_ref()
    }

    /// False for Merkle Tree Certificates and their CAs, which use SHA-256 and
    /// are not signed directly.
    pub fn is_cnsa2(&self) -> bool {
        self.mtc_proof.is_none() && self.extensions.mtc_ca.is_none()
    }

    /// First second of validity, in seconds since the Unix epoch.
    pub fn not_before(&self) -> u64 {
        let validity = self.inner.tbs_certificate().validity();
        validity.not_before.to_unix_duration().as_secs()
    }

    /// Last second of validity, in seconds since the Unix epoch.
    pub fn not_after(&self) -> u64 {
        let validity = self.inner.tbs_certificate().validity();
        validity.not_after.to_unix_duration().as_secs()
    }

    /// The underlying parsed structure.
    pub fn as_x509(&self) -> &x509_cert::Certificate {
        &self.inner
    }
}

impl PartialEq for Certificate {
    fn eq(&self, other: &Self) -> bool {
        self.der == other.der
    }
}

impl Eq for Certificate {}
