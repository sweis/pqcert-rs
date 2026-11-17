//! Tests that need crate internals: deterministic signing and raw envelopes.

use std::convert::Infallible;

use der::oid::db::rfc5280::{
    ID_KP_CLIENT_AUTH, ID_KP_EMAIL_PROTECTION, ID_KP_SERVER_AUTH, ID_KP_TIME_STAMPING,
};
use der::{Decode, Encode};
use getrandom::rand_core::{TryCryptoRng, TryRng};

use crate::encoding::{decode_one, sign_envelope, verify_envelope};
use crate::issue::build;
use crate::*;

/// All-zero randomness selects the deterministic variant of ML-DSA.
struct ZeroRng;

impl TryRng for ZeroRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> std::result::Result<u32, Infallible> {
        Ok(0)
    }

    fn try_next_u64(&mut self) -> std::result::Result<u64, Infallible> {
        Ok(0)
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> std::result::Result<(), Infallible> {
        dst.fill(0);
        Ok(())
    }
}

impl TryCryptoRng for ZeroRng {}

fn read(path: &str) -> Vec<u8> {
    std::fs::read(format!("{}/testdata/{path}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn key(path: &str) -> PrivateKey {
    PrivateKey::parse(&read(path)).unwrap()
}

fn cert(path: &str) -> Certificate {
    Certificate::parse(&read(path)).unwrap()
}

fn tbs(der: &[u8]) -> Vec<u8> {
    let cert = x509_cert::Certificate::from_der(der).unwrap();
    cert.tbs_certificate().to_der().unwrap()
}

fn subject(name: &str, alt_names: Vec<AltName>) -> Subject {
    let name = parse_name(name).unwrap();
    Subject { name, alt_names }
}

fn leaf_subject() -> Subject {
    let alt_names = vec![
        AltName::Dns("example.com".into()),
        AltName::Dns("*.example.com".into()),
        AltName::Ip("192.0.2.1".parse().unwrap()),
        AltName::Ip("2001:db8::1".parse().unwrap()),
        AltName::Email("a@example.com".into()),
        AltName::Uri("spiffe://example.com/a".into()),
    ];
    subject("CN=example.com", alt_names)
}

fn end_entity(purposes: &[der::asn1::ObjectIdentifier]) -> Usage {
    Usage::EndEntity {
        purposes: purposes.to_vec(),
    }
}

#[test]
fn reproduces_rfc_certificate_signatures() {
    let signer = key("rfc9881/ml-dsa-87-seed.key");
    for path in ["rfc9881/ml-dsa-87.crt", "rfc9935/ml-kem-1024.crt"] {
        let der = decode_one(&read(path), Certificate::PEM_LABEL).unwrap();
        verify_envelope(&der, signer.public_key()).unwrap();
        let signed = sign_envelope(&tbs(&der), &signer, &mut ZeroRng).unwrap();
        assert_eq!(signed, *der, "{path}");
    }
}

#[test]
fn reproduces_openssl_certificates() {
    let email = vec![AltName::Email("a@example.com".into())];
    // (certificate, subject key, issuer, subject, usage)
    let cases = [
        (
            "root",
            "root",
            None,
            subject("CN=Root,O=Example,C=US", vec![]),
            Usage::Ca { path_len: None },
        ),
        (
            "ca",
            "ca",
            Some("root"),
            subject("CN=CA", vec![]),
            Usage::Ca { path_len: Some(0) },
        ),
        (
            "leaf",
            "leaf",
            Some("ca"),
            leaf_subject(),
            end_entity(&[ID_KP_SERVER_AUTH, ID_KP_CLIENT_AUTH]),
        ),
        (
            "kem",
            "kem",
            Some("ca"),
            Subject {
                alt_names: email,
                ..Default::default()
            },
            end_entity(&[ID_KP_EMAIL_PROTECTION]),
        ),
        (
            "generalized-time",
            "root",
            None,
            subject("CN=Root", vec![]),
            Usage::Ca { path_len: None },
        ),
        (
            "self-signed-leaf",
            "leaf",
            None,
            subject("CN=Leaf", vec![]),
            end_entity(&[ID_KP_TIME_STAMPING]),
        ),
    ];
    for (name, key_name, issuer, subject, usage) in cases {
        let expected = cert(&format!("openssl/{name}.crt"));
        let template = Template {
            subject,
            usage,
            not_before: expected.not_before(),
            not_after: expected.not_after(),
        };
        let actual = build(
            &key(&format!("openssl/{}.key", issuer.unwrap_or(key_name))),
            issuer.map(|i| cert(&format!("openssl/{i}.crt"))).as_ref(),
            key(&format!("openssl/{key_name}.key")).public_key(),
            &template,
            expected.as_x509().tbs_certificate().serial_number().clone(),
            &mut ZeroRng,
        );
        assert_eq!(actual.unwrap(), expected, "{name}");
    }
}

#[test]
fn reproduces_openssl_request() {
    let usage = end_entity(&[ID_KP_SERVER_AUTH, ID_KP_CLIENT_AUTH]);
    let signer = key("openssl/leaf.key");
    let actual = Request::new_with_rng(&signer, &leaf_subject(), &usage, &mut ZeroRng).unwrap();
    let expected = Request::parse(&read("openssl/leaf.csr")).unwrap();
    assert_eq!(actual.as_der(), expected.as_der());
    assert_eq!(*expected.subject(), leaf_subject());
}

#[test]
fn limits_the_lifetime_of_every_certificate() {
    let (root_key, root) = (key("openssl/root.key"), cert("openssl/root.crt"));
    let public_key = key("openssl/leaf.key").public_key().clone();
    let longest = MAX_LIFETIME_DAYS * 86_400 - 1;
    for (seconds, allowed) in [(longest, true), (longest + 1, false)] {
        let template = |usage| Template {
            subject: subject("CN=a", vec![]),
            usage,
            not_before: root.not_before(),
            not_after: root.not_before() + seconds,
        };
        let server = template(end_entity(&[ID_KP_SERVER_AUTH]));
        let ca = |path_len| template(Usage::Ca { path_len });
        for result in [
            self_sign(&root_key, &ca(None)),
            self_sign(&root_key, &server),
            issue(&root_key, &root, &public_key, &ca(Some(0))),
            issue(&root_key, &root, &public_key, &server),
        ] {
            assert_eq!(result.is_ok(), allowed);
            assert_eq!(matches!(result, Err(Error::Lifetime)), !allowed);
        }
    }
}

#[test]
fn limits_the_length_of_a_chain() {
    let (key, root) = (key("openssl/root.key"), [cert("openssl/root.crt")]);
    let now = root[0].not_before();
    let mut chain = root.to_vec();
    // `issue` refuses to make unconstrained CAs.
    while chain.len() <= MAX_CHAIN_LEN {
        let template = Template {
            subject: subject(&format!("CN={}", chain.len()), vec![]),
            usage: Usage::Ca { path_len: None },
            not_before: now,
            not_after: now,
        };
        let (issuer, serial) = (Some(&chain[0]), 1u8.into());
        let cert = build(
            &key,
            issuer,
            key.public_key(),
            &template,
            serial,
            &mut ZeroRng,
        );
        chain.insert(0, cert.unwrap());
    }
    let verify = |chain| verify_chain(chain, &root, now).map_err(|e| e.to_string());
    verify(&chain[1..]).unwrap();
    assert!(verify(&chain).unwrap_err().contains("too long"));
    assert!(verify(&[]).unwrap_err().contains("empty"));
}

#[test]
fn keeps_subordinate_cas_within_the_limits_of_the_issuer() {
    let public_key = key("openssl/leaf.key").public_key().clone();
    for (name, path_len, expected) in [
        ("ca-server-only", Some(MAX_PATH_LEN), "ok"),
        ("ca-server-only", Some(MAX_PATH_LEN + 1), "at most 4"),
        ("ca-server-only", None, "at most 4"),
        ("ca-path-len-1", Some(0), "ok"),
        ("ca-path-len-1", Some(1), "below the issuer's"),
        ("ca-path-len-1", None, "below the issuer's"),
    ] {
        let issuer = cert(&format!("openssl/{name}.crt"));
        let template = Template {
            subject: subject("CN=a", vec![]),
            usage: Usage::Ca { path_len },
            not_before: issuer.not_before(),
            not_after: issuer.not_before(),
        };
        let result = issue(&key("openssl/ca.key"), &issuer, &public_key, &template);
        let actual = result.map_or_else(|e| e.to_string(), |_| "ok".into());
        assert!(actual.ends_with(expected), "{name} {path_len:?}: {actual}");
    }
}

#[test]
fn verifies_the_deepest_hierarchy_it_issues() {
    let (key, root) = (key("openssl/root.key"), [cert("openssl/root.crt")]);
    let now = root[0].not_before();
    let cas = (0..=MAX_PATH_LEN).rev().map(|path_len| Usage::Ca {
        path_len: Some(path_len),
    });
    let mut chain = root.to_vec();
    for usage in cas.chain([end_entity(&[ID_KP_SERVER_AUTH])]) {
        let template = Template {
            subject: subject(&format!("CN={}", chain.len()), vec![]),
            usage,
            not_before: now,
            not_after: now,
        };
        let cert = issue(&key, &chain[0], key.public_key(), &template);
        chain.insert(0, cert.unwrap());
    }
    verify_chain(&chain, &root, now).unwrap();
}

/// Replace the first occurrence of `from` with `to` inside the outermost
/// SEQUENCE of `der` and fix up that SEQUENCE's length.
fn patch(der: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    let body = der::asn1::AnyRef::from_der(der).unwrap().value();
    let at = body.windows(from.len()).position(|w| w == from).unwrap();
    let (before, rest) = body.split_at(at);
    let body = [before, to, rest.strip_prefix(from).unwrap()].concat();
    let any = der::asn1::AnyRef::new(der::Tag::Sequence, &body).unwrap();
    any.to_der().unwrap()
}

const ML_DSA_87: &[u8] = b"\x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x03\x13";
const ML_DSA_87_NULL: &[u8] = b"\x30\x0d\x06\x09\x60\x86\x48\x01\x65\x03\x04\x03\x13\x05\x00";
const HASH_ML_DSA_87: &[u8] = b"\x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x03\x22";
const ML_KEM_1024: &[u8] = b"\x30\x0b\x06\x09\x60\x86\x48\x01\x65\x03\x04\x04\x03";

/// Malformations that OpenSSL cannot produce, each carrying a valid signature.
#[test]
fn rejects_validly_signed_malformed_certificates() {
    let signer = key("openssl/root.key");
    let original = tbs(cert("openssl/ca.crt").as_der());
    let cases: &[(&[u8], &[u8], &str)] = &[
        (b"\xa0\x03\x02\x01\x02", b"", "version must be 3"),
        (b"\xa0\x03\x02\x01\x02", b"\xa0\x03\x02\x01\x01", "version"),
        (
            b"\xa0\x03\x02\x01\x02",
            b"\xa0\x03\x02\x01\x00",
            "canonical",
        ),
        (ML_DSA_87, ML_DSA_87_NULL, "parameters must be absent"),
        (ML_DSA_87, HASH_ML_DSA_87, "is not allowed"),
        (ML_DSA_87, ML_KEM_1024, "must be ML-DSA-87"),
        // GeneralizedTime before 2050.
        (b"\x30\x1e\x17\x0d29", b"\x30\x20\x18\x0f2029", "canonical"),
        (b"\x17\x0d30", b"\x17\x0d24", "notBefore is after notAfter"),
        // issuerUniqueID inserted before the extensions.
        (
            b"\xa3\x66\x30\x64",
            b"\x81\x02\x00\x01\xa3\x66\x30\x64",
            "unique",
        ),
        // authorityKeyIdentifier relabeled as a second keyUsage.
        (b"\x55\x1d\x23", b"\x55\x1d\x0f", "duplicate extension"),
        // critical = FALSE written out.
        (
            b"\x55\x1d\x0f\x01\x01\xff",
            b"\x55\x1d\x0f\x01\x01\x00",
            "canonical",
        ),
        (b"\x0c\x02CA", b"\x0c\x02C\0", "control characters"),
        (b"\x0c\x02CA", b"\x0c\x02C\xff", "not a valid"),
        (b"\x0c\x02CA", b"\x1e\x02\0A", "not a valid"),
    ];
    for &(from, to, expected) in cases {
        let der = sign_envelope(&patch(&original, from, to), &signer, &mut ZeroRng).unwrap();
        let error = Certificate::from_der(&der).unwrap_err().to_string();
        assert!(error.contains(expected), "{to:x?}: {error}");
    }
}

#[test]
fn rejects_changes_outside_the_signed_bytes() {
    let root = cert("openssl/root.crt");
    let der = root.as_der();
    let outer = [ML_DSA_87, b"\x03\x82\x12\x14\x00"].concat();

    for algorithm in [ML_DSA_87_NULL, HASH_ML_DSA_87, ML_KEM_1024] {
        let changed = [algorithm, b"\x03\x82\x12\x14\x00"].concat();
        assert!(Certificate::from_der(&patch(der, &outer, &changed)).is_err());
    }
    let unused_bits = patch(der, &outer, &[ML_DSA_87, b"\x03\x82\x12\x14\x01"].concat());
    assert!(verify_envelope(&unused_bits, root.public_key()).is_err());
    assert!(Certificate::from_der(&unused_bits).is_err());
    let longer = patch(
        der,
        &outer,
        &[ML_DSA_87, b"\x03\x82\x12\x15\x00\x00"].concat(),
    );
    assert!(Certificate::from_der(&longer).is_err());
    assert!(Certificate::from_der(&[der, &[0]].concat()).is_err());
}

#[test]
fn rejects_weak_public_keys() {
    let mut der = key("openssl/leaf.key").public_key().to_der().unwrap();
    der[22 + 32..].fill(0);
    assert!(matches!(PublicKey::from_der(&der), Err(Error::Key(_))));

    let mut der = key("openssl/kem.key").public_key().to_der().unwrap();
    der[22..24].fill(0xff);
    assert!(matches!(PublicKey::from_der(&der), Err(Error::Key(_))));
}

#[test]
fn checks_the_public_key_in_a_private_key() {
    let with_public_key = |private: &PrivateKey, public: &PublicKey| {
        let (der, spki) = (private.to_der().unwrap(), public.to_spki().unwrap());
        let mut info = pkcs8::PrivateKeyInfoRef::from_der(&der).unwrap();
        info.public_key = Some((&spki.subject_public_key).into());
        PrivateKey::from_der(&info.to_der().unwrap())
    };
    let (a, b) = (key("openssl/leaf.key"), key("openssl/ca.key"));
    assert!(with_public_key(&a, a.public_key()).is_ok());
    assert!(with_public_key(&a, b.public_key()).is_err());
}
