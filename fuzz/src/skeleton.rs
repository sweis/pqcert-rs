//! A skeleton is a certificate or request in which the public key and the
//! signature are each replaced by a one-octet key number. Mutations then hit
//! the structure, and re-signing gets them past the signature check.

use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};

use ml_dsa::{MlDsa87, Signer as _, SigningKey, signature::Keypair as _};

use crate::tlv::{self, BIT_STRING, SEQUENCE, Tlv};

const SIGNATURE_LEN: usize = 4627;
const MAX_CACHED_SIGNATURES: usize = 8192;

/// The keys root, ca, ca2 and leaf of scripts/gen-vectors.sh.
static SIGNERS: LazyLock<[SigningKey<MlDsa87>; 4]> =
    LazyLock::new(|| [1, 2, 3, 4].map(|seed| SigningKey::from_seed(&[seed; 32].into())));

/// The public keys of `SIGNERS`, then an ML-KEM key, which cannot sign.
static PUBLIC_KEYS: LazyLock<Vec<Vec<u8>>> = LazyLock::new(|| {
    let kem = pqcert::PrivateKey::parse(include_bytes!("../../testdata/openssl/kem.key"));
    let kem = kem.unwrap().public_key().to_der().unwrap();
    let kem = tlv::parse_one(&kem).unwrap().children()[1].value[1..].to_vec();
    let public = |key: &SigningKey<MlDsa87>| key.verifying_key().encode().to_vec();
    SIGNERS.iter().map(public).chain([kem]).collect()
});

/// A certificate or request built from a skeleton.
pub struct Expanded {
    pub der: Vec<u8>,
    /// The public key under which the signature verifies, if any.
    pub signer: Option<&'static [u8]>,
}

/// Fill in the keys and sign.
pub fn expand(skeleton: &[u8]) -> Option<Expanded> {
    expand_with(skeleton, true)
}

/// Fill in the keys and a dummy signature, which is much faster.
pub fn expand_unsigned(skeleton: &[u8]) -> Option<Vec<u8>> {
    Some(expand_with(skeleton, false)?.der)
}

fn expand_with(skeleton: &[u8], signed: bool) -> Option<Expanded> {
    let [tbs, algorithm, signature] = split(skeleton)?;
    let &[unused_bits, number] = signature.value else {
        return None;
    };
    let tbs = replace_key(tbs, |key| match key {
        &[number] => Some(PUBLIC_KEYS[usize::from(number) % PUBLIC_KEYS.len()].clone()),
        _ => None,
    })?;
    let signer = usize::from(number) % PUBLIC_KEYS.len();
    let signed = signed && signer < SIGNERS.len();
    let bits = match signed {
        true => sign(signer, &tbs),
        false => vec![0xff; SIGNATURE_LEN],
    };
    Some(Expanded {
        der: join(&tbs, algorithm, signature.tag, unused_bits, &bits),
        signer: signed.then(|| PUBLIC_KEYS[signer].as_slice()),
    })
}

/// The inverse of [`expand`]. A signature that none of our keys made becomes a dummy.
pub fn shrink(der: &[u8]) -> Option<Vec<u8>> {
    let [tbs, algorithm, signature] = split(der)?;
    let (&unused_bits, bits) = signature.value.split_first()?;
    let signer = (0..SIGNERS.len()).find(|&signer| sign(signer, tbs.raw) == bits);
    let signer = signer.unwrap_or(SIGNERS.len()) as u8;
    let tbs = replace_key(tbs, |key| {
        let number = PUBLIC_KEYS.iter().position(|known| known == key)?;
        Some(vec![number as u8])
    })?;
    Some(join(&tbs, algorithm, signature.tag, unused_bits, &[signer]))
}

/// The input of the `chain` target: a SEQUENCE of skeletons for the chain and
/// another for the trust anchors.
pub fn split_chain(input: &[u8]) -> Option<[Vec<&[u8]>; 2]> {
    let [chain, anchors] = tlv::parse(input)?[..] else {
        return None;
    };
    let [chain, anchors] = [chain, anchors].map(|list| tlv::parse(list.value));
    Some([chain?, anchors?].map(|list| list.iter().map(|skeleton| skeleton.raw).collect()))
}

pub fn join_chain(chain: &[Vec<u8>], anchors: &[Vec<u8>]) -> Vec<u8> {
    [chain, anchors]
        .map(|list| tlv::encode(SEQUENCE, &list.concat()))
        .concat()
}

fn split(signed: &[u8]) -> Option<[Tlv<'_>; 3]> {
    let outer = tlv::parse_one(signed).filter(|outer| outer.tag == SEQUENCE)?;
    tlv::parse(outer.value)?.try_into().ok()
}

fn join(tbs: &[u8], algorithm: Tlv<'_>, tag: u8, unused_bits: u8, bits: &[u8]) -> Vec<u8> {
    let signature = tlv::encode(tag, &[&[unused_bits], bits].concat());
    tlv::encode(SEQUENCE, &[tbs, algorithm.raw, &signature].concat())
}

/// Re-encode `tbs`, mapping the key in each field shaped like a SubjectPublicKeyInfo.
fn replace_key(tbs: Tlv<'_>, map: impl Fn(&[u8]) -> Option<Vec<u8>>) -> Option<Vec<u8>> {
    let replace = |field: Tlv<'_>| {
        let [algorithm, key] = tlv::parse(field.value)?[..] else {
            return None;
        };
        let (&unused_bits, bits) = key.value.split_first().filter(|_| key.tag == BIT_STRING)?;
        let key = tlv::encode(BIT_STRING, &[vec![unused_bits], map(bits)?].concat());
        Some(tlv::encode(field.tag, &[algorithm.raw, &key].concat()))
    };
    let fields = tlv::parse(tbs.value)?.into_iter();
    let fields: Vec<_> = fields
        .flat_map(|field| replace(field).unwrap_or_else(|| field.raw.to_vec()))
        .collect();
    Some(tlv::encode(tbs.tag, &fields))
}

/// Deterministic ML-DSA. Most mutations leave the rest of a chain unchanged,
/// so signatures are cached.
fn sign(signer: usize, message: &[u8]) -> Vec<u8> {
    type Cache = HashMap<(usize, Vec<u8>), Vec<u8>>;
    static CACHE: LazyLock<Mutex<Cache>> = LazyLock::new(Default::default);
    let mut cache = CACHE.lock().unwrap();
    if cache.len() >= MAX_CACHED_SIGNATURES {
        cache.clear();
    }
    let signature = cache.entry((signer, message.to_vec()));
    (signature.or_insert_with(|| SIGNERS[signer].sign(message).encode().to_vec())).clone()
}
