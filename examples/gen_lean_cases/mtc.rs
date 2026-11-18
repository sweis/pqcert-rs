//! Merkle tree proofs, built and checked without pqcert. Generated proofs cover a single
//! leaf. The answers for larger subtrees come from `testdata/mtc/certificates.tsv`.

use base64ct::{Base64, Encoding};
use der::asn1::AnyRef;
use der::{Decode, Reader, SliceReader};
use pqcert::Error;
use sha2::{Digest, Sha256};

use crate::builder::{Der, tlv};

pub const MIN_SERIAL: u64 = 1 << 48;

/// Binary and dotted forms. The first is also the CA in `testdata/mtc`.
pub const IDS: [(&[u8], &str); 2] = [
    (&[0x81, 0xfd, 0x59, 1], "32473.1"),
    (&[0x81, 0xfd, 0x59, 2], "32473.2"),
];

#[derive(Clone, Copy)]
pub enum Flaw {
    None,
    Truncated,
    Trailing,
    NoCosigner,
    OtherCosigner,
    RepeatedCosigner,
    EmptyCosigner,
    WrongSubtree,
    UnsortedExtensions,
}

pub const FLAWS: [Flaw; 8] = [
    Flaw::Truncated,
    Flaw::Trailing,
    Flaw::NoCosigner,
    Flaw::OtherCosigner,
    Flaw::RepeatedCosigner,
    Flaw::EmptyCosigner,
    Flaw::WrongSubtree,
    Flaw::UnsortedExtensions,
];

fn integer(width: usize, value: u64) -> Vec<u8> {
    value.to_be_bytes()[8 - width..].to_vec()
}

fn vector(width: usize, bytes: &[u8]) -> Vec<u8> {
    [&integer(width, bytes.len() as u64), bytes].concat()
}

fn fields(tbs: &[u8]) -> Vec<&[u8]> {
    let mut reader = SliceReader::new(AnyRef::from_der(tbs).unwrap().value()).unwrap();
    std::iter::from_fn(|| reader.tlv_bytes().ok()).collect()
}

fn serial(tbs: &[u8]) -> Option<u64> {
    let serial = fields(tbs).into_iter().find(|field| field[0] == 2);
    u64::from_der(serial.unwrap()).ok()
}

/// The hash of the subtree that holds only this version 3 certificate.
fn leaf_hash(tbs: &[u8]) -> Vec<u8> {
    let f = fields(tbs);
    let algorithm = fields(f[6])[0];
    let key_hash = tlv(4, &Sha256::digest(f[6]));
    let entry = [
        f[0],
        f[3],
        f[4],
        f[5],
        algorithm,
        &key_hash,
        &f[7..].concat(),
    ]
    .concat();
    Sha256::digest([&[0, 0, 0, 0, 1][..], &entry].concat()).to_vec()
}

fn subtree_prefix(id: usize, serial: u64) -> String {
    let (log, index) = (serial >> 48, serial % MIN_SERIAL);
    format!("trusted-subtree {} {log} {index} {} ", IDS[id].1, index + 1)
}

/// A line that trusts the hash of `tbs` for the single leaf that `serial` names.
pub fn trusted_subtree(id: usize, serial: u64, tbs: &[u8]) -> String {
    subtree_prefix(id, serial) + &Base64::encode_string(&leaf_hash(tbs))
}

/// The message that CA `id` signs for that subtree.
fn cosigned_leaf(tbs: &[u8], id: usize, serial: u64) -> Vec<u8> {
    let name = format!("oid/1.3.6.1.4.1.{}", IDS[id].1);
    let origin = format!("{name}.0.{}", serial >> 48);
    let index = serial % MIN_SERIAL;
    [
        b"subtree/v1\n\0".to_vec(),
        vector(1, name.as_bytes()),
        integer(8, 0),
        vector(1, origin.as_bytes()),
        integer(8, index),
        integer(8, index + 1),
        leaf_hash(tbs),
    ]
    .concat()
}

/// `sign` is `None` when the cosignature will not be checked.
pub fn prove(tbs: &[u8], id: usize, flaw: Flaw, sign: Option<impl Fn(&[u8]) -> Der>) -> Vec<u8> {
    let serial = serial(tbs).unwrap_or(0);
    let signature = sign.map_or(vec![0], |sign| sign(&cosigned_leaf(tbs, id, serial)));
    let cosign = |id: usize| [vector(1, IDS[id].0), vector(2, &signature)].concat();
    let cosignatures = match flaw {
        Flaw::NoCosigner => vec![],
        Flaw::OtherCosigner => cosign(1 - id),
        Flaw::RepeatedCosigner => [cosign(id), cosign(id)].concat(),
        Flaw::EmptyCosigner => [vec![0, 0, 0], cosign(id)].concat(),
        _ => cosign(id),
    };
    let start = serial % MIN_SERIAL + u64::from(matches!(flaw, Flaw::WrongSubtree));
    let extensions: &[u8] = match flaw {
        Flaw::UnsortedExtensions => &[0, 2, 0, 0, 0, 1, 0, 0],
        _ => &[],
    };
    let mut proof = [
        vector(2, extensions),
        integer(6, start),
        integer(6, start + 1),
        vector(2, &[]),
        vector(3, &cosignatures),
    ]
    .concat();
    match flaw {
        Flaw::Truncated => proof.truncate(proof.len() - 1),
        Flaw::Trailing => proof.push(0),
        _ => {}
    }
    proof
}

pub struct Proof<'a> {
    serial: u64,
    start: u64,
    cosignatures: Vec<(&'a [u8], &'a [u8])>,
}

const SUBTREE_MISMATCH: Error = Error::Mtc("inclusion proof does not match the trusted subtree");
const MALFORMED: Error = Error::Mtc("malformed MTCProof");

fn take<'a>(input: &mut &'a [u8], len: usize) -> Result<&'a [u8], Error> {
    input.split_off(..len).ok_or(MALFORMED)
}

fn take_integer(input: &mut &[u8], width: usize) -> Result<u64, Error> {
    let bytes = take(input, width)?;
    Ok(bytes.iter().fold(0, |n, &b| n << 8 | u64::from(b)))
}

fn take_vector<'a>(input: &mut &'a [u8], width: usize) -> Result<&'a [u8], Error> {
    let len = take_integer(input, width)?;
    take(input, len as usize)
}

/// The answer for `Proof::decode`.
pub fn decode<'a>(tbs: &[u8], mut proof: &'a [u8]) -> Result<Proof<'a>, Error> {
    let serial = serial(tbs).ok_or(Error::Mtc("serial number is out of range"))?;
    if serial < MIN_SERIAL {
        return Err(Error::Mtc("log number must not be zero"));
    }
    let mut extensions = take_vector(&mut proof, 2)?;
    let start = take_integer(&mut proof, 6)?;
    take(&mut proof, 6)?;
    take_vector(&mut proof, 2)?;
    let mut list = take_vector(&mut proof, 3)?;
    let mut cosignatures = vec![];
    while !list.is_empty() {
        cosignatures.push((take_vector(&mut list, 1)?, take_vector(&mut list, 2)?));
    }
    let ids: Vec<_> = cosignatures.iter().map(|(id, _)| (id.len(), *id)).collect();
    if ids.windows(2).any(|pair| pair[0] >= pair[1]) || ids.iter().any(|id| id.0 == 0) {
        return Err(Error::Mtc(
            "cosigner IDs must be non-empty, unique and sorted",
        ));
    }
    let mut types = vec![];
    while !extensions.is_empty() {
        types.push(take_integer(&mut extensions, 2)?);
        take_vector(&mut extensions, 2)?;
    }
    if types.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(Error::Mtc("entry extensions must be unique and sorted"));
    }
    if !proof.is_empty() {
        return Err(MALFORMED);
    }
    Ok(Proof {
        serial,
        start,
        cosignatures,
    })
}

/// The answer for `verify_proof` on a generated proof, under CA `id`.
pub fn verify(
    tbs: &[u8],
    proof: &Proof<'_>,
    id: usize,
    serials: std::ops::RangeInclusive<u64>,
    subtrees: &[String],
    verifies: impl Fn(&[u8], &[u8]) -> bool,
) -> Result<(), Error> {
    if !serials.contains(&proof.serial) {
        return Err(Error::Mtc("serial number is in a revoked range"));
    }
    if proof.start != proof.serial % MIN_SERIAL {
        return Err(Error::Mtc("invalid inclusion proof"));
    }
    let prefix = subtree_prefix(id, proof.serial);
    if let Some(line) = subtrees.iter().find(|line| line.starts_with(&prefix)) {
        let matches = *line == trusted_subtree(id, proof.serial, tbs);
        return matches.then_some(()).ok_or(SUBTREE_MISMATCH);
    }
    let (_, signature) = (proof.cosignatures.iter())
        .find(|(cosigner, _)| *cosigner == IDS[id].0)
        .ok_or(Error::Mtc(
            "subtree is neither trusted nor signed by the CA",
        ))?;
    let message = cosigned_leaf(tbs, id, proof.serial);
    verifies(&message, signature)
        .then_some(())
        .ok_or(Error::BadSignature)
}

/// The answer for `verify_proof` that an expected result in `certificates.tsv` implies.
pub fn stored_answer(expected: &str) -> Result<(), Error> {
    match expected {
        "revoked range" => Err(Error::Mtc("serial number is in a revoked range")),
        "signature verification failed" => Err(Error::BadSignature),
        "does not match the trusted subtree" => Err(SUBTREE_MISMATCH),
        "neither trusted nor signed" => Err(Error::Mtc(
            "subtree is neither trusted nor signed by the CA",
        )),
        "ok" => Ok(()),
        "whole number of bytes" | "unique and sorted" | "must match" | "is not allowed" => {
            Err(Error::Mtc("rejected before verify_proof"))
        }
        other => panic!("unknown expectation {other:?}"),
    }
}
