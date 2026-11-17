//! The `MTCProof` structure and its verification (sections 6.2 and 7.2).

use std::ops::Range;

use der::asn1::{AnyRef, ObjectIdentifier, OctetStringRef};
use der::{Decode, Encode, Sequence};
use sha2::Digest as _;
use x509_cert::ext::Extension;
use x509_cert::name::Name;
use x509_cert::spki::{AlgorithmIdentifierOwned, AlgorithmIdentifierRef};
use x509_cert::time::Validity;
use x509_cert::{TbsCertificate, Version};

use super::tree::{evaluate_inclusion_proof, leaf_hash};
use super::{Hash, INDEX_BITS, MAX_TREE_SIZE, MtcCa, TreeHasher, TrustAnchorId, TrustedSubtree};
use crate::certificate::Certificate;
use crate::error::{Error, Result};

pub(crate) const ID_ALG_MTC_PROOF: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.6.67");
pub(super) const PROOF_ALGORITHM: AlgorithmIdentifierRef<'static> = AlgorithmIdentifierRef {
    oid: ID_ALG_MTC_PROOF,
    parameters: None,
};

const TBS_CERT_ENTRY: u16 = 1;
const MALFORMED: Error = Error::Mtc("malformed MTCProof");

/// A signature over a subtree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cosignature {
    /// The cosigner's trust anchor ID in binary form.
    pub cosigner_id: Vec<u8>,
    /// The signature.
    pub signature: Vec<u8>,
}

/// The signature value of a Merkle Tree Certificate, together with the log
/// position that its serial number encodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// The number of the issuance log.
    pub log_number: u16,
    /// The index of the entry in the log.
    pub index: u64,
    /// The contents of the log entry's extensions field.
    pub entry_extensions: Vec<u8>,
    /// The subtree that contains the entry.
    pub subtree: Range<u64>,
    /// The inclusion proof, as concatenated hashes.
    pub inclusion_proof: Vec<u8>,
    /// Cosignatures, ordered by cosigner ID.
    pub cosignatures: Vec<Cosignature>,
}

impl Proof {
    pub(crate) fn decode(tbs: &TbsCertificate, signature_value: &[u8]) -> Result<Self> {
        let serial = u64::from_der(&tbs.serial_number().to_der()?)
            .map_err(|_| Error::Mtc("serial number is out of range"))?;
        let log_number = u16::try_from(serial >> INDEX_BITS).map_err(|_| MALFORMED)?;
        if log_number == 0 {
            return Err(Error::Mtc("log number must not be zero"));
        }

        let mut reader = Reader(signature_value);
        let proof = Self {
            log_number,
            index: serial & MAX_TREE_SIZE,
            entry_extensions: reader.vector(2)?.to_vec(),
            subtree: reader.integer(6)?..reader.integer(6)?,
            inclusion_proof: reader.vector(2)?.to_vec(),
            cosignatures: decode_cosignatures(reader.vector(3)?)?,
        };
        check_entry_extensions(&proof.entry_extensions)?;
        reader.0.is_empty().then_some(proof).ok_or(MALFORMED)
    }

    pub(super) fn encode(&self) -> Result<Vec<u8>> {
        let mut cosignatures = Vec::new();
        for cosignature in &self.cosignatures {
            put_vector(&mut cosignatures, 1, &cosignature.cosigner_id)?;
            put_vector(&mut cosignatures, 2, &cosignature.signature)?;
        }
        let mut out = Vec::new();
        put_vector(&mut out, 2, &self.entry_extensions)?;
        put_integer(&mut out, 6, self.subtree.start)?;
        put_integer(&mut out, 6, self.subtree.end)?;
        put_vector(&mut out, 2, &self.inclusion_proof)?;
        put_vector(&mut out, 3, &cosignatures)?;
        Ok(out)
    }

    pub(super) fn serial(&self) -> u64 {
        u64::from(self.log_number) << INDEX_BITS | self.index
    }
}

fn decode_cosignatures(bytes: &[u8]) -> Result<Vec<Cosignature>> {
    let mut reader = Reader(bytes);
    let mut cosignatures = Vec::new();
    while !reader.0.is_empty() {
        cosignatures.push(Cosignature {
            cosigner_id: reader.vector(1)?.to_vec(),
            signature: reader.vector(2)?.to_vec(),
        });
    }
    let ids = cosignatures.iter().map(|c| &c.cosigner_id);
    let is_ordered = ids.map(|id| (id.len(), id)).is_sorted_by(|a, b| a < b);
    if !is_ordered || cosignatures.iter().any(|c| c.cosigner_id.is_empty()) {
        return Err(Error::Mtc(
            "cosigner IDs must be non-empty, unique and sorted",
        ));
    }
    Ok(cosignatures)
}

fn check_entry_extensions(bytes: &[u8]) -> Result<()> {
    let mut reader = Reader(bytes);
    let mut types = Vec::new();
    while !reader.0.is_empty() {
        types.push(reader.integer(2)?);
        reader.vector(2)?;
    }
    if !types.is_sorted_by(|a, b| a < b) {
        return Err(Error::Mtc("entry extensions must be unique and sorted"));
    }
    Ok(())
}

/// A reader for the TLS presentation language.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, len: usize) -> Result<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(len).ok_or(MALFORMED)?;
        self.0 = rest;
        Ok(bytes)
    }

    fn integer(&mut self, width: usize) -> Result<u64> {
        let bytes = self.bytes(width)?.iter();
        Ok(bytes.fold(0, |value, &byte| value << 8 | u64::from(byte)))
    }

    fn vector(&mut self, width: usize) -> Result<&'a [u8]> {
        let len = self.integer(width)?;
        self.bytes(usize::try_from(len).map_err(|_| MALFORMED)?)
    }
}

fn put_integer(out: &mut Vec<u8>, width: usize, value: u64) -> Result<()> {
    let bytes = value.to_be_bytes();
    let (high, low) = bytes.split_at(bytes.len().saturating_sub(width));
    if high.iter().any(|&byte| byte != 0) {
        return Err(Error::Mtc("value is too large to encode"));
    }
    out.extend(low);
    Ok(())
}

fn put_vector(out: &mut Vec<u8>, width: usize, bytes: &[u8]) -> Result<()> {
    put_integer(out, width, bytes.len() as u64)?;
    out.extend(bytes);
    Ok(())
}

/// Section 5.2.1. Unique identifiers are omitted because the profile forbids them.
#[derive(Sequence)]
struct TbsCertificateLogEntry<'a> {
    #[asn1(context_specific = "0")]
    version: Version,
    issuer: Name,
    validity: Validity,
    subject: Name,
    subject_public_key_algorithm: AlgorithmIdentifierOwned,
    subject_public_key_info_hash: &'a OctetStringRef,
    #[asn1(context_specific = "3", optional = "true")]
    extensions: Option<Vec<Extension>>,
}

/// The `MTCLogEntry` that a certificate asserts is in the log.
pub(super) fn log_entry(tbs: &TbsCertificate, entry_extensions: &[u8]) -> Result<Vec<u8>> {
    let spki = tbs.subject_public_key_info();
    let spki_hash = TreeHasher::digest(spki.to_der()?);
    let entry = TbsCertificateLogEntry {
        version: tbs.version(),
        issuer: tbs.issuer().clone(),
        validity: *tbs.validity(),
        subject: tbs.subject().clone(),
        subject_public_key_algorithm: spki.algorithm.clone(),
        subject_public_key_info_hash: OctetStringRef::new(&spki_hash)?,
        extensions: tbs.extensions().cloned(),
    };
    let mut out = Vec::new();
    put_vector(&mut out, 2, entry_extensions)?;
    out.extend(TBS_CERT_ENTRY.to_be_bytes());
    out.extend(AnyRef::from_der(&entry.to_der()?)?.value());
    Ok(out)
}

/// The expiry of an entry that [`log_entry`] produced without extensions. Any
/// other entry is one that a CA must not certify (section 5.4).
pub(super) fn entry_not_after(entry: &[u8]) -> Result<u64> {
    let mut reader = Reader(entry);
    if reader.integer(2)? != 0 || reader.integer(2)? != u64::from(TBS_CERT_ENTRY) {
        return Err(Error::Mtc("unrecognized log entry"));
    }
    let der = AnyRef::new(der::Tag::Sequence, reader.0)?.to_der()?;
    let validity = TbsCertificateLogEntry::from_der(&der)?.validity;
    Ok(validity.not_after.to_unix_duration().as_secs())
}

/// The `CosignedSubtree` that the CA signs (section 5.3.1), with a zero timestamp.
pub(super) fn cosigned_subtree(
    ca: &TrustAnchorId,
    log_number: u16,
    subtree: &Range<u64>,
    hash: &Hash,
) -> Result<Vec<u8>> {
    let cosigner_name = format!("oid/1.3.6.1.4.1.{ca}");
    let log_origin = format!("{cosigner_name}.0.{log_number}");
    let mut out = b"subtree/v1\n\0".to_vec();
    put_vector(&mut out, 1, cosigner_name.as_bytes())?;
    put_integer(&mut out, 8, 0)?;
    put_vector(&mut out, 1, log_origin.as_bytes())?;
    put_integer(&mut out, 8, subtree.start)?;
    put_integer(&mut out, 8, subtree.end)?;
    out.extend(hash);
    Ok(out)
}

/// Section 7.2, with a policy that requires only the CA's cosignature.
pub(crate) fn verify_proof(
    cert: &Certificate,
    ca: &Certificate,
    parameters: &MtcCa,
    trusted: &[TrustedSubtree],
) -> Result<()> {
    let proof = (cert.mtc_proof()).ok_or(Error::Mtc(
        "a Merkle Tree CA must not sign certificates directly",
    ))?;
    parameters.check_serial(proof.serial())?;
    let entry = log_entry(cert.as_x509().tbs_certificate(), &proof.entry_extensions)?;
    let entry_hash = leaf_hash::<TreeHasher>(&entry);
    let hash = evaluate_inclusion_proof::<TreeHasher>(
        &proof.subtree,
        proof.index,
        &entry_hash,
        &proof.inclusion_proof,
    )
    .ok_or(Error::Mtc("invalid inclusion proof"))?;

    let ca_id = TrustAnchorId::from_name(ca.subject())?;
    let known = trusted.iter().find(|subtree| {
        subtree.ca == ca_id
            && subtree.log_number == proof.log_number
            && subtree.range == proof.subtree
    });
    if let Some(subtree) = known {
        let matches = subtree.hash == hash;
        return matches.then_some(()).ok_or(Error::Mtc(
            "inclusion proof does not match the trusted subtree",
        ));
    }

    let cosigner_id = ca_id.to_bytes();
    let cosignature = (proof.cosignatures.iter())
        .find(|c| c.cosigner_id == cosigner_id)
        .ok_or(Error::Mtc(
            "subtree is neither trusted nor signed by the CA",
        ))?;
    let message = cosigned_subtree(&ca_id, proof.log_number, &proof.subtree, &hash)?;
    ca.public_key().verify(&message, &cosignature.signature)
}
