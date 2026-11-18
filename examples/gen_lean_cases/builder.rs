//! Builds certificates and requests field by field, without the library, so that they
//! can break any rule. Also holds the names and keys that the cases draw from.

use std::collections::HashMap;
use std::sync::{LazyLock, Mutex};
use std::time::Duration;

use der::asn1::ObjectIdentifier;
use der::{DateTime, Encode};
use ml_dsa::{ExpandedSigningKey, MlDsa87};
use ml_kem::{DecapsulationKey1024, KeyExport as _};
use pqcert::{Error, PrivateKey};
use x509_cert::time::Time;

use crate::mtc::{self, Flaw};

pub type Der = Vec<u8>;

pub const ML_DSA_87: &str = "2.16.840.1.101.3.4.3.19";
pub const ML_KEM_1024: &str = "2.16.840.1.101.3.4.4.3";
pub const ML_DSA_65: &str = "2.16.840.1.101.3.4.3.18";
pub const HASH_ML_DSA_87: &str = "2.16.840.1.101.3.4.3.34";

pub const UNSIGNED: &str = "1.3.6.1.5.5.7.6.36";
pub const MTC_PROOF: &str = "1.3.6.1.5.5.7.6.67";

pub const SKI: &str = "2.5.29.14";
pub const KU: &str = "2.5.29.15";
pub const SAN: &str = "2.5.29.17";
pub const BC: &str = "2.5.29.19";
pub const CP: &str = "2.5.29.32";
pub const AKI: &str = "2.5.29.35";
pub const EKU: &str = "2.5.29.37";
pub const MTC_CA: &str = "1.3.6.1.5.5.7.1.38";
pub const KNOWN_EXTENSIONS: [&str; 8] = [BC, KU, EKU, SAN, SKI, AKI, CP, MTC_CA];
pub const EXTENSION_REQUEST: &str = "1.2.840.113549.1.9.14";

pub const ANY_PURPOSE: &str = "2.5.29.37.0";
pub const SERVER_AUTH: &str = "1.3.6.1.5.5.7.3.1";
pub const PURPOSES: [&str; 8] = [
    SERVER_AUTH,
    "1.3.6.1.5.5.7.3.2",
    "1.3.6.1.5.5.7.3.3",
    "1.3.6.1.5.5.7.3.4",
    "1.3.6.1.5.5.7.3.8",
    "1.3.6.1.5.5.7.3.9",
    "1.3.6.1.4.1.32473.1",
    ANY_PURPOSE,
];

pub const SIGNATURE_LEN: usize = 4627;
pub const CA_BITS: u16 = 1 << 5 | 1 << 6;

// --- DER ---

pub fn tlv(tag: u8, value: &[u8]) -> Der {
    let length = der::Length::try_from(value.len()).unwrap();
    [&[tag][..], &length.to_der().unwrap(), value].concat()
}

pub fn seq(parts: &[Der]) -> Der {
    tlv(0x30, &parts.concat())
}

pub fn oid(dotted: &str) -> Der {
    ObjectIdentifier::new_unwrap(dotted).to_der().unwrap()
}

pub fn bits(unused: u8, bytes: &[u8]) -> Der {
    tlv(0x03, &[&[unused], bytes].concat())
}

pub fn algorithm(dotted: &str) -> Der {
    seq(&[oid(dotted)])
}

pub fn algorithm_with_null(dotted: &str) -> Der {
    seq(&[oid(dotted), vec![5, 0]])
}

fn time(seconds: u64) -> Der {
    let time = DateTime::from_unix_duration(Duration::from_secs(seconds)).unwrap();
    Time::from(time).to_der().unwrap()
}

pub fn basic_constraints(ca: bool, path_len: Option<u8>) -> Der {
    let ca = if ca { vec![1, 1, 0xff] } else { vec![] };
    seq(&[ca, path_len.map_or(vec![], |n| n.to_der().unwrap())])
}

/// Bit `i` of `mask` is bit `i` of the KeyUsage BIT STRING.
pub fn key_usage(mask: u16) -> Der {
    let used = 16 - mask.leading_zeros() as usize;
    let bytes = mask.reverse_bits().to_be_bytes();
    bits(
        (used.div_ceil(8) * 8 - used) as u8,
        &bytes[..used.div_ceil(8)],
    )
}

pub fn purposes(dotted: &[&str]) -> Der {
    seq(&dotted.iter().map(|p| oid(p)).collect::<Vec<_>>())
}

pub fn policies(dotted: &[&str]) -> Der {
    seq(&dotted.iter().map(|p| algorithm(p)).collect::<Vec<_>>())
}

pub fn authority_key_id(id: Option<&[u8]>, issuer: Option<&[Der]>, serial: Option<&[u8]>) -> Der {
    seq(&[
        id.map_or(vec![], |id| tlv(0x80, id)),
        issuer.map_or(vec![], |names| tlv(0xa1, &names.concat())),
        serial.map_or(vec![], |serial| tlv(0x82, serial)),
    ])
}

pub fn mtc_parameters(algorithm: Der, min_serial: u64, max_serial: u64) -> Der {
    seq(&[
        algorithm,
        min_serial.to_der().unwrap(),
        max_serial.to_der().unwrap(),
    ])
}

pub fn directory_name(name: &[u8]) -> Der {
    tlv(0xa4, name)
}

// --- Names ---

const CN: &str = "2.5.4.3";
const COUNTRY: &str = "2.5.4.6";
const ORG: &str = "2.5.4.10";
const UTF8: u8 = 0x0c;
const PRINTABLE: u8 = 0x13;

fn attribute(kind: &str, tag: u8, value: &[u8]) -> Der {
    seq(&[oid(kind), tlv(tag, value)])
}

fn name(rdns: &[&[Der]]) -> Der {
    let rdns: Vec<_> = rdns.iter().map(|rdn| tlv(0x31, &rdn.concat())).collect();
    seq(&rdns)
}

pub fn cn(text: &str) -> Der {
    name(&[&[attribute(CN, UTF8, text.as_bytes())]])
}

pub fn empty_name() -> Der {
    seq(&[])
}

fn trust_anchor_name(id: &[u8]) -> Der {
    name(&[&[attribute("1.3.6.1.5.5.7.25.3", 0x0d, id)]])
}

/// The name of the Merkle Tree CA `mtc::IDS[id]`.
pub fn mtc_name(id: usize) -> Der {
    trust_anchor_name(mtc::IDS[id].0)
}

pub fn invalid_mtc_name() -> Der {
    trust_anchor_name(&[0x80, 1])
}

pub fn unsigned_issuer() -> Der {
    name(&[&[attribute("1.3.6.1.5.5.7.25.1", UTF8, b"")]])
}

/// A name that matches a valid `cn(..)` under RFC 5280 section 7.1 but is encoded
/// differently. Other names are returned as they are.
pub fn similar(name: &[u8]) -> Der {
    let text = name.get(13..).unwrap_or_default();
    if !text.is_empty() && text.iter().all(u8::is_ascii_alphanumeric) && name[10..12] == [3, UTF8] {
        return [&name[..11], &[PRINTABLE], &name[12..]].concat();
    }
    name.to_vec()
}

/// Valid names. Those in one group match under RFC 5280 section 7.1 or reorder attributes.
pub fn similar_names() -> Vec<Vec<Der>> {
    let (a, b) = (attribute(CN, UTF8, b"a"), attribute(ORG, UTF8, b"b"));
    let (a1, b1) = (std::slice::from_ref(&a), std::slice::from_ref(&b));
    let printable = name(&[&[attribute(CN, PRINTABLE, b"My CA")]]);
    vec![
        vec![cn("My CA"), cn("my ca"), cn(" My   CA "), printable],
        vec![
            name(&[a1, b1]),
            name(&[b1, a1]),
            name(&[&[a.clone(), b.clone()]]),
        ],
        vec![name(&[a1])],
        vec![name(&[&[attribute(ORG, UTF8, b"a")]])],
        vec![empty_name()],
    ]
}

/// Names that `check_name` rejects, with the error it reports.
pub fn bad_names() -> Vec<(Der, Error)> {
    let one = |kind, tag, value: &[u8]| name(&[&[attribute(kind, tag, value)]]);
    let not_a_string = "name attribute is not a valid PrintableString, UTF8String or IA5String";
    let rules = [
        (name(&[&[]]), "name has an empty RDN"),
        (one(CN, 0x1e, b"\0a"), not_a_string),
        (one(CN, UTF8, b"\xff"), not_a_string),
        (one(CN, UTF8, b""), "name attribute is empty"),
        (
            one(CN, UTF8, b"a\0"),
            "name attribute has control characters",
        ),
        (
            one(COUNTRY, UTF8, b"US"),
            "name attribute has the wrong string type",
        ),
        (
            one(COUNTRY, PRINTABLE, b"USA"),
            "name attribute has the wrong length",
        ),
        (unsigned_issuer(), "name attribute is empty"),
    ];
    let invalid_id = (invalid_mtc_name(), Error::Mtc("invalid trust anchor ID"));
    let rules = rules.map(|(name, rule)| (name, Error::Profile(rule)));
    rules.into_iter().chain([invalid_id]).collect()
}

pub fn bad_name_encodings() -> Vec<Der> {
    bad_names().into_iter().map(|(name, _)| name).collect()
}

pub const EMAIL: u8 = 0x81;
pub const DNS: u8 = 0x82;
pub const URI: u8 = 0x86;
pub const IP: u8 = 0x87;

/// Each is valid only as its own kind.
pub const GOOD_TEXT: [(u8, &str); 5] = [
    (DNS, "a.example"),
    (DNS, "example.com"),
    (DNS, "*.example.com"),
    (EMAIL, "a@example.com"),
    (URI, "spiffe://example.com/a"),
];

/// Text that is invalid as every kind. The last is in `testdata/openssl`.
pub const BAD_TEXT: [&str; 3] = ["", "a b", "a\0b"];

/// A valid DNS name of 250 characters, for certificates near the size limit.
pub fn long_dns_name() -> String {
    format!("{0}.{0}.{0}.{0}.aa", "a".repeat(61))
}

/// OID contents that `const-oid` accepts but that are not canonical.
pub const PADDED_OID: &[u8] = &[0x2a, 0x80, 3];
pub const OVERSIZED_OID: &[u8] = &[0x2a, 0x90, 0x80, 0x80, 0x80, 3];

/// Alternative names of every kind, valid and invalid.
pub fn general_names() -> Vec<Der> {
    let texts = GOOD_TEXT.iter().map(|(_, text)| *text).chain(BAD_TEXT);
    let mut names: Vec<_> = texts
        .flat_map(|text| [EMAIL, DNS, URI].map(|tag| tlv(tag, text.as_bytes())))
        .collect();
    names.extend([0, 3, 4, 5, 8, 15, 16, 17, 32].map(|len| tlv(IP, &vec![1; len])));
    names.extend([cn("a"), empty_name()].map(|name| directory_name(&name)));
    names.extend(bad_names().iter().map(|(name, _)| directory_name(name)));
    names.push(tlv(0xa0, &[oid("1.2.3"), tlv(0xa0, &[5, 0])].concat()));
    names.push(tlv(
        0xa0,
        &[oid("1.2.3"), tlv(0xa0, &tlv(6, PADDED_OID))].concat(),
    ));
    names.extend([&[0x2a, 3], PADDED_OID, OVERSIZED_OID].map(|oid| tlv(0x88, oid)));
    names
}

// --- Keys ---

pub const DSA_KEYS: usize = 4;
/// The index of the ML-KEM key in `KEYS`.
pub const KEM: usize = DSA_KEYS;

pub struct Key {
    pub private: PrivateKey,
    pub spki: Der,
    signer: Option<ExpandedSigningKey<MlDsa87>>,
}

pub static KEYS: LazyLock<Vec<Key>> = LazyLock::new(|| {
    let key = |index: usize| {
        let (id, len) = if index == KEM {
            (ML_KEM_1024, 64)
        } else {
            (ML_DSA_87, 32)
        };
        let seed = vec![index as u8 + 1; len];
        let pkcs8 = seq(&[vec![2, 1, 0], algorithm(id), tlv(4, &tlv(0x80, &seed))]);
        let signer = (index != KEM)
            .then(|| ExpandedSigningKey::<MlDsa87>::from_seed(seed[..].try_into().unwrap()));
        let public = match &signer {
            Some(signer) => signer.verifying_key().encode().to_vec(),
            None => DecapsulationKey1024::from_seed(seed[..].try_into().unwrap())
                .encapsulation_key()
                .to_bytes()
                .to_vec(),
        };
        Key {
            private: PrivateKey::from_der(&pkcs8).unwrap(),
            spki: seq(&[algorithm(id), bits(0, &public)]),
            signer,
        }
    };
    (0..=KEM).map(key).collect()
});

pub fn key_bytes(index: usize) -> &'static [u8] {
    &KEYS[index].spki[22..]
}

/// Public keys with the wrong algorithm, parameters, length or value.
pub fn bad_keys() -> Vec<Der> {
    let (dsa, kem) = (key_bytes(0), key_bytes(KEM));
    let zero_t1 = [&dsa[..32], &vec![0; dsa.len() - 32]].concat();
    let unreduced = [&[0xff, 0xff], &kem[2..]].concat();
    let even = [&dsa[..dsa.len() - 1], &[0]].concat();
    vec![
        seq(&[algorithm(ML_DSA_65), bits(0, dsa)]),
        seq(&[algorithm_with_null(ML_DSA_65), bits(0, dsa)]),
        seq(&[algorithm_with_null(ML_DSA_87), bits(0, dsa)]),
        seq(&[algorithm_with_null(ML_KEM_1024), bits(0, kem)]),
        seq(&[algorithm(ML_DSA_87), bits(1, &even)]),
        seq(&[algorithm(ML_DSA_87), bits(0, kem)]),
        seq(&[algorithm(ML_KEM_1024), bits(0, dsa)]),
        seq(&[algorithm(ML_DSA_87), bits(0, &zero_t1)]),
        seq(&[algorithm(ML_KEM_1024), bits(0, &unreduced)]),
    ]
}

// --- Certificates and requests ---

#[derive(Clone)]
pub enum Signature {
    By(usize),
    /// A second valid signature, made with other randomness.
    Again(usize),
    /// A valid signature with one bit changed.
    Corrupt(usize),
    /// A proof for the Merkle Tree CA `id`, cosigned with `key` if there is one.
    Proof {
        id: usize,
        key: Option<usize>,
        flaw: Flaw,
    },
    Zeros {
        unused: u8,
        len: usize,
    },
}

/// Deterministic, and remembered because the same certificates recur.
fn sign(key: usize, message: &[u8]) -> Vec<u8> {
    static SIGNED: LazyLock<Mutex<HashMap<(usize, Der), Der>>> = LazyLock::new(Default::default);
    let signer = KEYS[key].signer.as_ref().unwrap();
    let sign = || signer.sign_deterministic(message, b"").unwrap().encode();
    let mut signed = SIGNED.lock().unwrap();
    let entry = signed.entry((key, message.to_vec()));
    entry.or_insert_with(|| sign().to_vec()).clone()
}

impl Signature {
    fn envelope(&self, message: Der, algorithm: &[u8]) -> Der {
        let signature = match *self {
            Self::By(key) => bits(0, &sign(key, &message)),
            Self::Again(key) => {
                let signer = KEYS[key].signer.as_ref().unwrap();
                let signature = signer.sign_internal(&[&[0, 0], &message], &[1; 32].into());
                bits(0, &signature.encode())
            }
            Self::Corrupt(key) => {
                let mut signature = sign(key, &message);
                signature[0] ^= 1;
                bits(0, &signature)
            }
            Self::Proof { id, key, flaw } => {
                let sign = key.map(|key| move |message: &[u8]| sign(key, message));
                bits(0, &mtc::prove(&message, id, flaw, sign))
            }
            Self::Zeros { unused, len } => bits(unused, &vec![0; len]),
        };
        seq(&[message, algorithm.to_vec(), signature])
    }
}

#[derive(Clone)]
pub struct Extension {
    pub oid: &'static str,
    pub critical: bool,
    pub value: Der,
}

pub fn encode_extensions(extensions: &[Extension]) -> Der {
    let encode = |e: &Extension| {
        let critical = if e.critical { vec![1, 1, 0xff] } else { vec![] };
        seq(&[oid(e.oid), critical, tlv(4, &e.value)])
    };
    seq(&extensions.iter().map(encode).collect::<Vec<_>>())
}

#[derive(Clone)]
pub struct Cert {
    pub version: u8,
    pub serial: Vec<u8>,
    pub tbs_algorithm: Der,
    pub issuer: Der,
    pub not_before: u64,
    pub not_after: u64,
    pub subject: Der,
    pub spki: Der,
    /// The encoded `issuerUniqueID` and `subjectUniqueID` fields.
    pub unique_ids: [Der; 2],
    pub extensions: Vec<Extension>,
    pub algorithm: Der,
    pub signature: Signature,
}

impl Cert {
    /// Replace the extension, or add it at the end.
    pub fn set(&mut self, oid: &'static str, critical: bool, value: Der) {
        let extension = Extension {
            oid,
            critical,
            value,
        };
        match self.extensions.iter_mut().find(|e| e.oid == oid) {
            Some(existing) => *existing = extension,
            None => self.extensions.push(extension),
        }
    }

    pub fn remove(&mut self, oid: &str) {
        self.extensions.retain(|e| e.oid != oid);
    }

    pub fn to_der(&self) -> Der {
        let optional = |present: bool, der: Der| if present { der } else { vec![] };
        let tbs = seq(&[
            optional(self.version != 0, tlv(0xa0, &[2, 1, self.version])),
            tlv(2, &self.serial),
            self.tbs_algorithm.clone(),
            self.issuer.clone(),
            seq(&[time(self.not_before), time(self.not_after)]),
            self.subject.clone(),
            self.spki.clone(),
            self.unique_ids.concat(),
            optional(
                !self.extensions.is_empty(),
                tlv(0xa3, &encode_extensions(&self.extensions)),
            ),
        ]);
        self.signature.envelope(tbs, &self.algorithm)
    }
}

/// `attributes` are `(type, values)` pairs.
pub fn request(
    subject: &[u8],
    spki: &[u8],
    attributes: &[(&str, Vec<Der>)],
    algorithm: &[u8],
    signature: &Signature,
) -> Der {
    let set = |tag: u8, mut items: Vec<Der>| {
        items.sort();
        tlv(tag, &items.concat())
    };
    let encode = |(kind, values): &(&str, Vec<Der>)| seq(&[oid(kind), set(0x31, values.clone())]);
    let attributes = set(0xa0, attributes.iter().map(encode).collect());
    let info = seq(&[vec![2, 1, 0], subject.to_vec(), spki.to_vec(), attributes]);
    signature.envelope(info, algorithm)
}
