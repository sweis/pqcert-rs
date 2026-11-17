//! Decoding and encoding of the X.509 extensions we understand.

use std::collections::BTreeSet;

use der::asn1::{ObjectIdentifier, OctetString};
use der::oid::AssociatedOid;
use der::oid::db::rfc5280;
use der::{Decode, Encode};
use x509_cert::ext::Extension;
use x509_cert::ext::pkix::{
    AuthorityKeyIdentifier, BasicConstraints, CertificatePolicies, ExtendedKeyUsage, KeyUsage,
    KeyUsages, SubjectAltName, SubjectKeyIdentifier,
};

use crate::encoding::decode_canonical;
use crate::error::{Result, ensure};
use crate::key::Algorithm;
use crate::mtc::MtcCa;
use crate::name::{AltName, Subject};

/// What the subject's key may be used for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Usage {
    /// A certification authority.
    Ca {
        /// The maximum number of intermediate CAs below this one. Self-signing
        /// requires `None`. Issuing requires a value up to [`crate::MAX_PATH_LEN`].
        path_len: Option<u8>,
    },
    /// An end entity.
    EndEntity {
        /// Extended key usage OIDs. A certificate needs at least one.
        purposes: Vec<ObjectIdentifier>,
    },
}

/// A decoded extension value and whether it was marked critical.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decoded<T> {
    /// The criticality flag.
    pub critical: bool,
    /// The extension value.
    pub value: T,
}

/// The extensions of a certificate or request, decoded but not yet checked
/// against the profile.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[allow(missing_docs)]
pub struct Extensions {
    pub basic_constraints: Option<Decoded<BasicConstraints>>,
    pub key_usage: Option<Decoded<KeyUsage>>,
    pub extended_key_usage: Option<Decoded<ExtendedKeyUsage>>,
    pub subject_alt_name: Option<Decoded<SubjectAltName>>,
    pub subject_key_id: Option<Decoded<SubjectKeyIdentifier>>,
    pub authority_key_id: Option<Decoded<AuthorityKeyIdentifier>>,
    pub policies: Option<Decoded<CertificatePolicies>>,
    pub mtc_ca: Option<Decoded<MtcCa>>,
    /// Everything else, undecoded.
    pub other: Vec<Extension>,
}

impl Extensions {
    /// Decode a list of extensions, rejecting duplicates and non-canonical values.
    pub fn decode(extensions: &[Extension]) -> Result<Self> {
        let oids = extensions.iter().map(|ext| ext.extn_id);
        ensure(all_distinct(oids), "duplicate extension")?;

        let mut out = Self::default();
        for ext in extensions {
            match ext.extn_id {
                BasicConstraints::OID => out.basic_constraints = Some(decode(ext)?),
                KeyUsage::OID => out.key_usage = Some(decode(ext)?),
                ExtendedKeyUsage::OID => out.extended_key_usage = Some(decode(ext)?),
                SubjectAltName::OID => out.subject_alt_name = Some(decode(ext)?),
                SubjectKeyIdentifier::OID => out.subject_key_id = Some(decode(ext)?),
                AuthorityKeyIdentifier::OID => out.authority_key_id = Some(decode(ext)?),
                CertificatePolicies::OID => out.policies = Some(decode(ext)?),
                MtcCa::OID => out.mtc_ca = Some(decode(ext)?),
                _ => out.other.push(ext.clone()),
            }
        }
        Ok(out)
    }

    /// Whether basicConstraints asserts `cA`.
    pub fn is_ca(&self) -> bool {
        self.basic_constraints
            .as_ref()
            .is_some_and(|bc| bc.value.ca)
    }

    /// The pathLenConstraint, if any.
    pub fn path_len(&self) -> Option<u8> {
        self.basic_constraints.as_ref()?.value.path_len_constraint
    }

    /// The extended key usage OIDs, if the extension is present.
    pub fn purposes(&self) -> Option<&[ObjectIdentifier]> {
        Some(&self.extended_key_usage.as_ref()?.value.0)
    }

    /// The subject key identifier, if any.
    pub fn subject_key_id(&self) -> Option<&[u8]> {
        Some(self.subject_key_id.as_ref()?.value.0.as_bytes())
    }

    /// The keyIdentifier field of the authority key identifier, if any.
    pub fn authority_key_id(&self) -> Option<&[u8]> {
        let aki = &self.authority_key_id.as_ref()?.value;
        Some(aki.key_identifier.as_ref()?.as_bytes())
    }
}

pub(crate) fn all_distinct(mut items: impl Iterator<Item: Ord>) -> bool {
    let mut seen = BTreeSet::new();
    items.all(|item| seen.insert(item))
}

fn decode<'a, T>(extension: &'a Extension) -> Result<Decoded<T>>
where
    T: Decode<'a, Error = der::Error> + Encode,
{
    Ok(Decoded {
        critical: extension.critical,
        value: decode_canonical(extension.extn_value.as_bytes())?,
    })
}

pub(crate) fn encode<T: AssociatedOid + Encode>(critical: bool, value: &T) -> Result<Extension> {
    Ok(Extension {
        extn_id: T::OID,
        critical,
        extn_value: OctetString::new(value.to_der()?)?,
    })
}

/// The extensions that describe a subject and its key usage. Certificates and
/// requests both start from these.
pub(crate) fn encode_subject_extensions(
    algorithm: Algorithm,
    subject: &Subject,
    usage: &Usage,
) -> Result<Vec<Extension>> {
    let mut extensions = Vec::new();
    match usage {
        Usage::Ca { path_len } => {
            let constraints = BasicConstraints {
                ca: true,
                path_len_constraint: *path_len,
            };
            let key_usage = KeyUsage(KeyUsages::KeyCertSign | KeyUsages::CRLSign);
            extensions.push(encode(true, &constraints)?);
            extensions.push(encode(true, &key_usage)?);
        }
        Usage::EndEntity { purposes } => {
            let key_usage = match algorithm {
                Algorithm::MlDsa87 => KeyUsages::DigitalSignature,
                Algorithm::MlKem1024 => KeyUsages::KeyEncipherment,
            };
            extensions.push(encode(true, &KeyUsage(key_usage.into()))?);
            if !purposes.is_empty() {
                ensure(
                    all_distinct(purposes.iter().copied()),
                    "duplicate extended key usage",
                )?;
                ensure(
                    !purposes.contains(&rfc5280::ANY_EXTENDED_KEY_USAGE),
                    "anyExtendedKeyUsage must not be asserted",
                )?;
                // RFC 3161 section 2.3: time stamping is critical and stands alone.
                let critical = purposes.contains(&rfc5280::ID_KP_TIME_STAMPING);
                ensure(
                    !critical || purposes.len() == 1,
                    "time stamping must be the only purpose",
                )?;
                extensions.push(encode(critical, &ExtendedKeyUsage(purposes.clone()))?);
            }
        }
    }
    if !subject.alt_names.is_empty() {
        let names = subject.alt_names.iter().map(AltName::to_general_name);
        let names = SubjectAltName(names.collect::<Result<_>>()?);
        extensions.push(encode(subject.name.is_empty(), &names)?);
    }
    Ok(extensions)
}
