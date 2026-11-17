//! The certificate that represents a Merkle Tree CA (section 5.5).

use der::asn1::{Any, ObjectIdentifier};
use der::oid::AssociatedOid;
use der::referenced::{OwnedToRef, RefToOwned};
use der::{Sequence, Tag};
use x509_cert::name::Name;
use x509_cert::spki::{AlgorithmIdentifierOwned, AlgorithmIdentifierRef};

use super::id::single_attribute_name;
use super::{INDEX_BITS, TrustAnchorId};
use crate::certificate::Certificate;
use crate::encoding::encode_envelope;
use crate::error::{Error, Result, ensure};
use crate::extensions::{Usage, encode};
use crate::issue::{IssuerFields, Template, encode_tbs, key_id_extensions, random_serial};
use crate::key::{Algorithm, PublicKey};
use crate::name::Subject;

/// RFC 9925.
pub(crate) const ID_ALG_UNSIGNED: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.6.36");
const ID_RDNA_UNSIGNED: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.25.1");

const MIN_SERIAL: u64 = 1 << INDEX_BITS;

/// The `id-pe-mtcCertificationAuthority-SHA256` extension.
#[derive(Clone, Debug, PartialEq, Eq, Sequence)]
pub struct MtcCa {
    /// The cosigner's signature algorithm.
    pub signature_algorithm: AlgorithmIdentifierOwned,
    /// Serial numbers below this one are revoked.
    pub min_serial: u64,
    /// Serial numbers above this one are revoked.
    pub max_serial: u64,
}

impl AssociatedOid for MtcCa {
    const OID: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.1.38");
}

impl MtcCa {
    pub(crate) fn check(&self) -> Result<()> {
        Algorithm::require_signature(self.signature_algorithm.owned_to_ref())?;
        ensure(
            self.min_serial >= MIN_SERIAL && self.max_serial >= MIN_SERIAL,
            "Merkle Tree CA serial bounds must be at least 2^48",
        )
    }

    pub(super) fn check_serial(&self, serial: u64) -> Result<()> {
        let is_allowed = (self.min_serial..=self.max_serial).contains(&serial);
        is_allowed
            .then_some(())
            .ok_or(Error::Mtc("serial number is in a revoked range"))
    }
}

/// The placeholder issuer of RFC 9925 section 3.2.
pub(crate) fn unsigned_issuer() -> Result<Name> {
    single_attribute_name(ID_RDNA_UNSIGNED, Any::new(Tag::Utf8String, [])?)
}

/// Create the unsigned trust anchor certificate of a Merkle Tree CA.
///
/// `public_key` must not also be used by a CA that signs certificates directly.
pub fn create_ca(
    public_key: &PublicKey,
    id: &TrustAnchorId,
    not_before: u64,
    not_after: u64,
) -> Result<Certificate> {
    if public_key.algorithm() != Algorithm::MlDsa87 {
        return Err(Error::Key("a CA key must be ML-DSA-87"));
    }
    let template = Template {
        subject: Subject {
            name: id.to_name()?,
            alt_names: Vec::new(),
        },
        usage: Usage::Ca { path_len: None },
        not_before,
        not_after,
    };
    let parameters = MtcCa {
        signature_algorithm: Algorithm::MlDsa87.identifier().ref_to_owned(),
        min_serial: MIN_SERIAL,
        max_serial: u64::MAX,
    };
    let mut extensions = key_id_extensions(&id.to_bytes(), None)?;
    extensions.push(encode(true, &parameters)?);

    let algorithm = AlgorithmIdentifierRef {
        oid: ID_ALG_UNSIGNED,
        parameters: None,
    };
    let issuer = IssuerFields {
        serial_number: random_serial()?,
        algorithm,
        name: unsigned_issuer()?,
        extensions,
    };
    let tbs = encode_tbs(&template, public_key, issuer)?;
    Certificate::from_der(&encode_envelope(&tbs, algorithm, &[])?)
}
