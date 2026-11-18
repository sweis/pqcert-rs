//! Maps DER to the text form of the model's types (`lean/Conformance/Parse.lean`) and
//! attaches the answers of the primitives. Answers come from the tables in `builder.rs` or
//! from the cryptographic and DER crates, never from pqcert.

use std::collections::HashMap;

use der::asn1::{AnyRef, BitString, ObjectIdentifier};
use der::oid::AssociatedOid;
use der::{Decode, Encode, Reader, Sequence, SliceReader, Tag, Tagged};
use ml_dsa::{MlDsa87, Signature, VerifyingKey};
use pqcert::{AltName, Certificate, Error, Request, Template, Usage};
use sha2::{Digest, Sha384};
use x509_cert::ext::Extension;
use x509_cert::ext::pkix::name::GeneralName;
use x509_cert::ext::pkix::{
    AuthorityKeyIdentifier, BasicConstraints, CertificatePolicies, ExtendedKeyUsage, KeyUsage,
    SubjectAltName, SubjectKeyIdentifier,
};
use x509_cert::name::Name;
use x509_cert::request::CertReq;
use x509_cert::spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned};

use crate::builder as build;
use crate::mtc;

#[derive(Sequence)]
struct MtcCa {
    signature_algorithm: AlgorithmIdentifierOwned,
    min_serial: u64,
    max_serial: u64,
}

impl AssociatedOid for MtcCa {
    const OID: ObjectIdentifier = ObjectIdentifier::new_unwrap(build::MTC_CA);
}

/// What a `verify` case knows beyond the certificate being rendered.
#[derive(Default)]
pub struct Context<'a> {
    pub certificates: &'a [&'a build::Der],
    pub subtrees: &'a [String],
    /// The answer for a vector whose proof `mtc.rs` cannot check.
    pub stored: Option<&'a Result<(), Error>>,
}

pub fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".into();
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn digest(bytes: &[u8]) -> String {
    hex(&Sha384::digest(bytes)[..8])
}

pub fn opt<T>(value: Option<T>, f: impl Fn(T) -> String) -> String {
    value.map_or(".".into(), f)
}

pub fn list<T>(
    sep: &str,
    items: impl IntoIterator<Item = T>,
    f: impl FnMut(T) -> String,
) -> String {
    let items: Vec<_> = items.into_iter().map(f).collect();
    if items.is_empty() {
        ".".into()
    } else {
        items.join(sep)
    }
}

fn escape(text: &str) -> String {
    text.replace(' ', "_").replace(',', "+")
}

pub fn error(error: &Error) -> String {
    escape(&match error {
        Error::Der(_) => "Der".into(),
        Error::Encoding(_) => "Encoding".into(),
        Error::UnsupportedAlgorithm(oid) => format!("UnsupportedAlgorithm:{oid}"),
        Error::Key(reason) => format!("Key:{reason}"),
        Error::Name(_) => "Name".into(),
        Error::Profile(rule) => format!("Profile:{rule}"),
        Error::UnsupportedExtension(oid) => format!("UnsupportedExtension:{oid}"),
        Error::BadSignature => "BadSignature".into(),
        Error::Path(reason) => format!("Path:{reason}"),
        Error::Validity {
            not_before,
            not_after,
            ..
        } => format!(
            "Validity:{}:{}",
            not_before.unix_duration().as_secs(),
            not_after.unix_duration().as_secs()
        ),
        Error::Lifetime => "Lifetime".into(),
        Error::PathLen => "PathLen".into(),
        Error::Mtc(reason) => format!("Mtc:{reason}"),
        Error::Signing => "Signing".into(),
        other => format!("Unmodelled:{other}"),
    })
}

pub fn result<T>(result: &Result<T, Error>, ok: impl FnOnce(&T) -> String) -> String {
    match result {
        Ok(value) => format!("ok:{}", ok(value)),
        Err(e) => format!("err:{}", error(e)),
    }
}

fn canonical<'a, T: Decode<'a, Error = der::Error> + Encode>(der: &'a [u8]) -> Result<T, Error> {
    let value = T::from_der(der)?;
    if value.to_der()? != der {
        return Err(Error::Profile("encoding is not canonical DER"));
    }
    if !oids_are_canonical(der) {
        return Err(Error::Profile(
            "object identifier is not canonical or too large",
        ));
    }
    Ok(value)
}

fn answer(result: &Result<(), Error>) -> String {
    result.as_ref().map_or_else(error, |()| "ok".into())
}

/// No arc has a leading zero digit or needs more than 32 bits.
fn oid_is_canonical(bytes: &[u8]) -> bool {
    let value = |arc: &[u8]| arc.iter().fold(0, |n, &b| n << 7 | u128::from(b & 0x7f));
    (bytes.split_inclusive(|b| b & 0x80 == 0)).all(|arc| arc[0] != 0x80 && value(arc) >> 32 == 0)
}

/// Values that do not decode are opaque.
fn oids_are_canonical(der: &[u8]) -> bool {
    let mut reader = SliceReader::new(der).unwrap();
    std::iter::from_fn(|| AnyRef::decode(&mut reader).ok()).all(|any| match any.tag() {
        Tag::ObjectIdentifier if ObjectIdentifier::from_bytes(any.value()).is_ok() => {
            oid_is_canonical(any.value())
        }
        tag => !tag.is_constructed() || oids_are_canonical(any.value()),
    })
}

fn mtc_id(name: &Name) -> Result<usize, Error> {
    let der = name.to_der().unwrap();
    let id = (0..mtc::IDS.len()).find(|&id| build::mtc_name(id) == der);
    id.ok_or(Error::Mtc(if der == build::invalid_mtc_name() {
        "invalid trust anchor ID"
    } else {
        "name is not a trust anchor ID"
    }))
}

fn rdns(name: &Name, sep: &str) -> String {
    list(sep, name.iter_rdn(), |rdn| hex(&rdn.to_der().unwrap()))
}

fn name(name: &Name) -> String {
    let der = name.to_der().unwrap();
    let bad = build::bad_names().into_iter().find(|(bad, _)| *bad == der);
    let check = bad.map_or("ok".into(), |(_, e)| error(&e));
    let anchor = answer(&mtc_id(name).map(drop));
    format!("{}!{check}!{anchor}", rdns(name, "/"))
}

fn text(kind: char, tag: u8, text: &str) -> String {
    let valid = build::GOOD_TEXT.contains(&(tag, text))
        || (tag == build::DNS && text == build::long_dns_name());
    format!("{kind}{}!{}", hex(text.as_bytes()), u8::from(valid))
}

fn general_name(general: &GeneralName) -> String {
    match general {
        GeneralName::Rfc822Name(s) => text('e', build::EMAIL, s.as_str()),
        GeneralName::DnsName(s) => text('d', build::DNS, s.as_str()),
        GeneralName::UniformResourceIdentifier(s) => text('u', build::URI, s.as_str()),
        GeneralName::DirectoryName(n) => format!("n{}", name(n)),
        GeneralName::IpAddress(octets) => format!("i{}", hex(octets.as_bytes())),
        GeneralName::RegisteredId(oid) => {
            let valid = oid_is_canonical(oid.as_bytes());
            format!("r{}!{}", hex(oid.as_bytes()), u8::from(valid))
        }
        other => format!("o{}", hex(&other.to_der().unwrap())),
    }
}

fn extension_value(id: &str, der: &[u8]) -> Result<String, Error> {
    let oids =
        |oids: &mut dyn Iterator<Item = ObjectIdentifier>| list(",", oids, |o| o.to_string());
    Ok(match id {
        build::BC => {
            let bc: BasicConstraints = canonical(der)?;
            let path_len = opt(bc.path_len_constraint, |n| n.to_string());
            format!("bc|{}|{path_len}", u8::from(bc.ca))
        }
        build::KU => {
            let mask = canonical::<KeyUsage>(der)?.0.bits();
            let set = (0..16).filter(|i| mask >> i & 1 == 1);
            format!("ku|{}", list(",", set, |i| i.to_string()))
        }
        build::EKU => format!(
            "eku|{}",
            oids(&mut canonical::<ExtendedKeyUsage>(der)?.0.into_iter())
        ),
        build::SAN => format!(
            "san|{}",
            list(",", &canonical::<SubjectAltName>(der)?.0, general_name)
        ),
        build::SKI => format!(
            "ski|{}",
            hex(canonical::<SubjectKeyIdentifier>(der)?.0.as_bytes())
        ),
        build::AKI => {
            let aki: AuthorityKeyIdentifier = canonical(der)?;
            let names = |names: Vec<GeneralName>| match names.as_slice() {
                [] => "[]".into(),
                names => list(",", names, general_name),
            };
            format!(
                "aki|{}|{}|{}",
                opt(aki.key_identifier, |id| hex(id.as_bytes())),
                opt(aki.authority_cert_issuer, names),
                opt(aki.authority_cert_serial_number, |s| hex(s.as_bytes())),
            )
        }
        build::CP => {
            let policies: CertificatePolicies = canonical(der)?;
            format!(
                "cp|{}",
                oids(&mut policies.0.iter().map(|p| p.policy_identifier))
            )
        }
        build::MTC_CA => {
            let ca: MtcCa = canonical(der)?;
            let id = algorithm(&ca.signature_algorithm);
            format!("mtc|{id}|{}|{}", ca.min_serial, ca.max_serial)
        }
        _ => format!("other|{id}"),
    })
}

fn extensions(extensions: &[Extension]) -> String {
    list("&", extensions, |ext| {
        let id = ext.extn_id.to_string();
        let value = extension_value(&id, ext.extn_value.as_bytes())
            .unwrap_or_else(|e| format!("bad|{id}|{}", error(&e)));
        format!("{}|{value}", u8::from(ext.critical))
    })
}

fn algorithm(id: &AlgorithmIdentifierOwned) -> String {
    match &id.parameters {
        Some(parameters) => format!("{}~{}", id.oid, hex(&parameters.to_der().unwrap())),
        None => id.oid.to_string(),
    }
}

fn spki_value(spki: &SubjectPublicKeyInfoOwned) -> String {
    let key = spki.subject_public_key.raw_bytes();
    let dsa = match key.len() {
        2592 if key[32..].iter().any(|&b| b != 0) => "ok",
        2592 => "Key:ML-DSA public key has t1 = 0",
        _ => "Key:wrong length",
    };
    let kem = match key.try_into().map(ml_kem::EncapsulationKey1024::new) {
        Ok(Ok(_)) => "ok",
        Ok(Err(_)) => "Key:ML-KEM public key fails the modulus check",
        Err(_) => "Key:wrong length",
    };
    let unused = spki.subject_public_key.unused_bits();
    let id = algorithm(&spki.algorithm);
    format!(
        "{id}^{unused}~{}^{}^{}",
        digest(key),
        escape(dsa),
        escape(kem)
    )
}

pub fn spki(der: &[u8]) -> String {
    spki_value(&SubjectPublicKeyInfoOwned::from_der(der).unwrap())
}

/// RFC 7093 section 2, method 2.
pub fn key_id(key: &[u8]) -> String {
    hex(&Sha384::digest(key)[..20])
}

/// The raw public key in a certificate.
pub fn subject_key(der: &[u8]) -> Vec<u8> {
    let cert = x509_cert::Certificate::from_der(der).unwrap();
    let spki = cert.tbs_certificate().subject_public_key_info();
    spki.subject_public_key.raw_bytes().to_vec()
}

fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (key.try_into(), Signature::try_from(signature)) else {
        return false;
    };
    VerifyingKey::<MlDsa87>::decode(key).verify_with_context(message, b"", &signature)
}

pub fn to_be_signed(der: &[u8]) -> &[u8] {
    let body = AnyRef::from_der(der).unwrap().value();
    SliceReader::new(body).unwrap().tlv_bytes().unwrap()
}

/// `decode;answers`: whether the proof decodes, and whether each Merkle Tree CA in the
/// case accepts it.
fn proof(der: &[u8], context: &Context<'_>) -> String {
    let cert = x509_cert::Certificate::from_der(der).unwrap();
    let tbs = to_be_signed(der);
    let proof = match mtc::decode(tbs, cert.signature().raw_bytes()) {
        Ok(proof) if cert.tbs_certificate().version() as u8 == 2 => proof,
        other => return format!("{};.", answer(&other.map(drop))),
    };
    let answers = context.certificates.iter().filter_map(|other| {
        let ca = x509_cert::Certificate::from_der(other).unwrap();
        let (_, parameters) = ca.tbs_certificate().get_extension::<MtcCa>().ok()??;
        let id = mtc_id(ca.tbs_certificate().subject()).ok()?;
        let serials = parameters.min_serial..=parameters.max_serial;
        let key = subject_key(other);
        let verifies = |message: &[u8], signature: &[u8]| verify(&key, message, signature);
        let check = || mtc::verify(tbs, &proof, id, serials, context.subtrees, verifies);
        let result = context.stored.map_or_else(|| answer(&check()), answer);
        Some(format!("{}={result}", digest(to_be_signed(other))))
    });
    format!("ok;{}", list(",", answers, |answer| answer))
}

/// Renders signed objects and remembers which keys verify them.
#[derive(Default)]
pub struct Renderer {
    verifies: HashMap<(String, String), bool>,
}

impl Renderer {
    /// `message;algorithm;signature`, listing which of `keys` verify the envelope `der`.
    fn envelope(
        &mut self,
        der: &[u8],
        id: &AlgorithmIdentifierOwned,
        signature: &BitString,
        keys: &[Vec<u8>],
    ) -> String {
        let (message, bytes) = (to_be_signed(der), signature.raw_bytes());
        let id_of_der = digest(der);
        let signers = keys.iter().filter(|key| {
            let entry = self.verifies.entry((id_of_der.clone(), digest(key)));
            *entry.or_insert_with(|| verify(key, message, bytes))
        });
        let signers = list(",", signers, |key| digest(key));
        let (unused, len) = (signature.unused_bits(), bytes.len());
        let (message, id) = (digest(message), algorithm(id));
        format!("{message};{id};{unused}~{len}~{}~{signers}", digest(bytes))
    }

    /// Panics if the outer DER is rejected, because that is outside the model.
    pub fn x509(&mut self, der: &[u8], keys: &[Vec<u8>]) -> String {
        self.x509_in(der, keys, &Context::default())
    }

    pub fn x509_in(&mut self, der: &[u8], keys: &[Vec<u8>], context: &Context<'_>) -> String {
        let cert: x509_cert::Certificate = canonical(der).unwrap();
        let tbs = cert.tbs_certificate();
        let unique_id = |id: &BitString| format!("{}~{}", id.unused_bits(), hex(id.raw_bytes()));
        [
            (tbs.version() as u8).to_string(),
            hex(tbs.serial_number().as_bytes()),
            algorithm(tbs.signature()),
            name(tbs.issuer()),
            tbs.validity()
                .not_before
                .to_unix_duration()
                .as_secs()
                .to_string(),
            tbs.validity()
                .not_after
                .to_unix_duration()
                .as_secs()
                .to_string(),
            name(tbs.subject()),
            spki_value(tbs.subject_public_key_info()),
            opt(tbs.issuer_unique_id().as_ref(), unique_id),
            opt(tbs.subject_unique_id().as_ref(), unique_id),
            extensions(tbs.extensions().map_or(&[], Vec::as_slice)),
            self.envelope(der, cert.signature_algorithm(), cert.signature(), keys),
            proof(der, context),
        ]
        .join(";")
    }

    pub fn cert_req(&mut self, der: &[u8]) -> String {
        let req: CertReq = canonical(der).unwrap();
        let requests = (req.info.attributes.iter())
            .filter(|attribute| attribute.oid.to_string() == build::EXTENSION_REQUEST)
            .flat_map(|attribute| attribute.values.iter());
        let requests = list("#", requests, |value| {
            match canonical::<Vec<Extension>>(&value.to_der().unwrap()) {
                Ok(list) => format!("={}", extensions(&list)),
                Err(e) => format!("!{}", error(&e)),
            }
        });
        let key = req.info.public_key.subject_public_key.raw_bytes().to_vec();
        let envelope = self.envelope(der, &req.algorithm, &req.signature, &[key]);
        let (subject, spki) = (name(&req.info.subject), spki_value(&req.info.public_key));
        format!("{subject};{spki};{requests};{envelope}")
    }
}

fn ip_octets(address: &std::net::IpAddr) -> Vec<u8> {
    match address {
        std::net::IpAddr::V4(v4) => v4.octets().to_vec(),
        std::net::IpAddr::V6(v6) => v6.octets().to_vec(),
    }
}

pub fn template(template: &Template) -> String {
    let alt_names = list(",", &template.subject.alt_names, |alt| match alt {
        AltName::Dns(s) => text('d', build::DNS, s),
        AltName::Email(s) => text('e', build::EMAIL, s),
        AltName::Uri(s) => text('u', build::URI, s),
        AltName::Ip(address) => format!("i{}", hex(&ip_octets(address))),
    });
    let usage = match &template.usage {
        Usage::Ca { path_len } => format!("ca|{}", opt(*path_len, |n| n.to_string())),
        Usage::EndEntity { purposes } => format!("ee|{}", list(",", purposes, |p| p.to_string())),
    };
    let subject = name(&template.subject.name);
    format!(
        "{subject};{alt_names};{usage};{};{}",
        template.not_before, template.not_after
    )
}

/// What the accessors return.
pub fn certificate(cert: &Certificate) -> String {
    let e = cert.extensions();
    [
        cert.public_key().algorithm().to_string(),
        e.is_ca().to_string(),
        opt(e.path_len(), |n| n.to_string()),
        opt(e.purposes(), |p| list(",", p, |p| p.to_string())),
        opt(e.subject_key_id(), hex),
        opt(e.authority_key_id(), hex),
        list(",", &e.other, |ext| ext.extn_id.to_string()),
        cert.mtc_proof().is_some().to_string(),
        cert.is_cnsa2().to_string(),
    ]
    .join(":")
}

pub fn request(request: &Request) -> String {
    let alt_names = list(",", &request.subject().alt_names, |alt| match alt {
        AltName::Dns(s) => format!("d{}", hex(s.as_bytes())),
        AltName::Email(s) => format!("e{}", hex(s.as_bytes())),
        AltName::Uri(s) => format!("u{}", hex(s.as_bytes())),
        AltName::Ip(address) => format!("i{}", hex(&ip_octets(address))),
    });
    let algorithm = request.public_key().algorithm();
    format!(
        "{algorithm}:{}:{alt_names}",
        rdns(&request.subject().name, ",")
    )
}
