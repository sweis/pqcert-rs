#![allow(clippy::arithmetic_side_effects)]

use std::io;

use der::oid::db::rfc5280::{ID_KP_EMAIL_PROTECTION, ID_KP_SERVER_AUTH};
use der::{Decode, Encode};
use getrandom::SysRng;

use super::proof::{PROOF_ALGORITHM, cosigned_subtree, log_entry};
use super::*;
use crate::encoding::{encode_envelope, sign_envelope};
use crate::*;

const NOW: u64 = 1_893_456_000;
const DAY: u64 = 86_400;

fn unhex(text: &str) -> Vec<u8> {
    let byte = |pair: &[u8]| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap();
    text.trim_end().as_bytes().chunks(2).map(byte).collect()
}

fn key(name: &str) -> PrivateKey {
    let path = format!("{}/testdata/openssl/{name}.key", env!("CARGO_MANIFEST_DIR"));
    PrivateKey::parse(&std::fs::read(path).unwrap()).unwrap()
}

fn template(name: &str, usage: Usage, days: u64) -> Template {
    Template {
        subject: Subject {
            name: parse_name(name).unwrap(),
            alt_names: Vec::new(),
        },
        usage,
        not_before: NOW,
        not_after: NOW + days * DAY,
    }
}

fn server(name: &str, days: u64) -> Template {
    let purposes = vec![ID_KP_SERVER_AUTH];
    template(name, Usage::EndEntity { purposes }, days)
}

/// A CA whose log is stored in a string.
struct Ca {
    key: PrivateKey,
    cert: [Certificate; 1],
    stored: String,
}

impl Ca {
    fn new(id: &str) -> Self {
        let key = key("root");
        let cert = create_ca(key.public_key(), &id.parse().unwrap(), NOW, NOW + 90 * DAY).unwrap();
        let stored = Log::create(&cert, 1).unwrap();
        let cert = [cert];
        Self { key, cert, stored }
    }

    fn log(&self) -> Log {
        Log::read(self.stored.as_bytes()).unwrap()
    }

    fn issue(&mut self, subject_key: &str, template: &Template) -> Result<Certificate> {
        let (mut log, subject_key) = (self.log(), key(subject_key));
        let append = |line: &str| {
            self.stored.push_str(line);
            Ok(())
        };
        log.issue(
            &self.key,
            &self.cert[0],
            subject_key.public_key(),
            template,
            append,
        )
    }

    fn add_landmark(&mut self) {
        let mut log = self.log();
        log.add_landmark(|line| {
            self.stored.push_str(line);
            Ok(())
        })
        .unwrap();
    }

    fn verify(&self, chain: &[Certificate], subtrees: &[TrustedSubtree]) -> String {
        verify_chain_with_subtrees(chain, &self.cert, subtrees, NOW)
            .map_or_else(|e| e.to_string(), |_| "ok".into())
    }
}

fn tbs(cert: &Certificate) -> Vec<u8> {
    cert.as_x509().tbs_certificate().to_der().unwrap()
}

fn with_proof(cert: &Certificate, change: impl FnOnce(&mut Proof)) -> Result<Certificate> {
    let mut proof = cert.mtc_proof().unwrap().clone();
    change(&mut proof);
    Certificate::from_der(&encode_envelope(
        &tbs(cert),
        PROOF_ALGORITHM,
        &proof.encode()?,
    )?)
}

fn replace(der: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    assert_eq!(from.len(), to.len());
    let at = der.windows(from.len()).position(|w| w == from).unwrap();
    [&der[..at], to, &der[at + from.len()..]].concat()
}

#[test]
fn matches_reference_encodings() {
    for line in include_str!("../../testdata/mtc/log_entries.tsv").lines() {
        let fields: Vec<_> = line.split('\t').map(unhex).collect();
        let tbs = x509_cert::TbsCertificate::from_der(&fields[0]).unwrap();
        assert_eq!(log_entry(&tbs, &fields[1]).unwrap(), fields[2]);
    }

    let der = unhex(include_str!("../../testdata/mtc/ca_p256.hex"));
    let reference = x509_cert::Certificate::from_der(&der).unwrap();
    let ours = Ca::new("32473.1");
    let ours = ours.cert[0].as_x509();
    assert_eq!(reference.signature_algorithm(), ours.signature_algorithm());
    assert_eq!(reference.signature(), ours.signature());
    let (reference, ours) = (reference.tbs_certificate(), ours.tbs_certificate());
    assert_eq!(reference.issuer(), ours.issuer());
    assert_eq!(reference.subject(), ours.subject());
    let extensions = Extensions::decode(reference.extensions().unwrap()).unwrap();
    assert!(extensions.mtc_ca.unwrap().critical);
}

#[test]
fn cosigned_subtree_follows_section_5_3_1() {
    let hash = [0xaa; 32].into();
    let message = cosigned_subtree(&"32473.1".parse().unwrap(), 2, &(4..7), &hash).unwrap();
    let expected = [
        b"subtree/v1\n\0".as_slice(),
        b"\x17oid/1.3.6.1.4.1.32473.1",
        &[0; 8],
        b"\x1boid/1.3.6.1.4.1.32473.1.0.2",
        &4u64.to_be_bytes(),
        &7u64.to_be_bytes(),
        &[0xaa; 32],
    ];
    assert_eq!(message, expected.concat());
}

#[test]
fn issues_standalone_and_landmark_relative_certificates() {
    let mut ca = Ca::new("32473.1");
    let mut certs = Vec::new();
    for i in 0..13 {
        certs.push(
            ca.issue("leaf", &server(&format!("CN={i}"), 20 - i))
                .unwrap(),
        );
        if i == 4 {
            assert!(ca.log().landmark_relative(&certs[0]).is_err());
            ca.add_landmark();
        }
    }
    let purposes = vec![ID_KP_EMAIL_PROTECTION];
    let kem = template("CN=kem", Usage::EndEntity { purposes }, 30);
    certs.push(ca.issue("kem", &kem).unwrap());
    ca.add_landmark();
    let stored = ca.stored.clone();
    ca.add_landmark();
    assert_eq!(ca.stored, stored, "an unchanged log needs no landmark");

    let log = ca.log();
    let subtrees = log.active_subtrees(NOW).unwrap();
    let ranges: Vec<_> = subtrees.iter().map(|s| s.range.clone()).collect();
    assert_eq!(ranges, [0..4, 4..5, 4..8, 8..14]);
    assert_eq!(log.active_subtrees(NOW + 20 * DAY + 1).unwrap().len(), 2);
    assert_eq!(log.active_subtrees(NOW + 30 * DAY + 1).unwrap().len(), 0);
    let text: String = subtrees
        .iter()
        .map(|s| format!("{s}\n# comment\n"))
        .collect();
    assert_eq!(
        TrustedSubtree::parse_all(text.as_bytes()).unwrap(),
        subtrees
    );

    for cert in certs {
        let compact = [log.landmark_relative(&cert).unwrap()];
        assert!(!cert.is_cnsa2() && compact[0].as_der().len() + 4000 < cert.as_der().len());
        assert_eq!(ca.verify(&compact, &subtrees), "ok");
        assert!(
            ca.verify(&compact, &[])
                .contains("neither trusted nor signed")
        );
        assert_eq!(ca.verify(&[cert.clone(), ca.cert[0].clone()], &[]), "ok");
        assert_eq!(ca.verify(&[cert], &subtrees), "ok");
    }
}

#[test]
fn rejects_bad_proofs() {
    let mut ca = Ca::new("32473.1");
    let certs: Vec<_> = (0..3)
        .map(|i| ca.issue("leaf", &server(&format!("CN={i}"), 1)).unwrap())
        .collect();
    ca.add_landmark();
    let subtrees = ca.log().active_subtrees(NOW).unwrap();
    let (standalone, compact) = (&certs[1], ca.log().landmark_relative(&certs[1]).unwrap());
    let grease = |id: &[u8]| Cosignature {
        cosigner_id: id.to_vec(),
        signature: vec![1, 2, 3],
    };

    type Change = fn(&mut Proof);
    let cases: [(&Certificate, Change, &str); 8] = [
        (
            standalone,
            |p| p.cosignatures[0].signature[9] ^= 1,
            "signature verification",
        ),
        (
            standalone,
            |p| p.cosignatures[0].cosigner_id[3] = 2,
            "neither trusted",
        ),
        (
            standalone,
            |p| p.entry_extensions = vec![0, 1, 0, 0],
            "signature verification",
        ),
        (standalone, |p| p.subtree = 0..1, "invalid inclusion proof"),
        (standalone, |p| p.subtree = 1..3, "invalid inclusion proof"),
        (&compact, |p| p.inclusion_proof[0] ^= 1, "does not match"),
        (
            &compact,
            |p| p.inclusion_proof.push(0),
            "invalid inclusion proof",
        ),
        (
            &compact,
            |p| p.inclusion_proof.clear(),
            "invalid inclusion proof",
        ),
    ];
    for (cert, change, expected) in cases {
        let result = ca.verify(&[with_proof(cert, change).unwrap()], &subtrees);
        assert!(result.contains(expected), "{expected}: {result}");
    }

    // Unknown cosigners are ignored, but must be unique and sorted.
    let greased = with_proof(standalone, |p| {
        p.cosignatures.insert(0, grease(&[0xff]));
        p.cosignatures.push(grease(&[0x81, 0xfd, 0x59, 2]));
    });
    assert_eq!(ca.verify(&[greased.unwrap()], &[]), "ok");
    for id in [&[0xff][..], &[0x81, 0xfd, 0x59, 1], &[0x81, 0xfd, 0x59, 0]] {
        assert!(with_proof(standalone, |p| p.cosignatures.push(grease(id))).is_err());
    }
    assert!(with_proof(standalone, |p| p.cosignatures.insert(0, grease(&[]))).is_err());
    for extensions in [&[0, 1, 0][..], &[0, 1, 0, 0, 0, 1, 0, 0]] {
        assert!(with_proof(standalone, |p| p.entry_extensions = extensions.to_vec()).is_err());
    }
    let trailing = [standalone.mtc_proof().unwrap().encode().unwrap(), vec![0]].concat();
    let der = encode_envelope(&tbs(standalone), PROOF_ALGORITHM, &trailing).unwrap();
    assert!(Certificate::from_der(&der).is_err());

    // The serial number is not in the entry, but it selects the log and index.
    let serial = b"\x02\x07\x01\0\0\0\0\0\x01";
    for (other, expected) in [
        (b"\x02\x07\x01\0\0\0\0\0\0", "does not match"),
        (b"\x02\x07\x02\0\0\0\0\0\x01", "neither trusted"),
    ] {
        let moved = Certificate::from_der(&replace(compact.as_der(), serial, other)).unwrap();
        assert!(ca.verify(&[moved], &subtrees).contains(expected));
    }

    // A subtree of another CA is not trusted for this one.
    let mut foreign = subtrees.clone();
    foreign
        .iter_mut()
        .for_each(|s| s.ca = "32473.2".parse().unwrap());
    assert!(ca.verify(&[compact], &foreign).contains("neither trusted"));
}

#[test]
fn every_byte_of_a_compact_certificate_is_authenticated() {
    let mut ca = Ca::new("32473.1");
    let certs: Vec<_> = (0..3)
        .map(|i| ca.issue("leaf", &server(&format!("CN={i}"), 1)).unwrap())
        .collect();
    ca.add_landmark();
    let subtrees = ca.log().active_subtrees(NOW).unwrap();
    let original = ca.log().landmark_relative(&certs[0]).unwrap();
    for i in 0..original.as_der().len() {
        let mut der = original.as_der().to_vec();
        der[i] ^= 1;
        let accepted =
            Certificate::from_der(&der).is_ok_and(|c| ca.verify(&[c], &subtrees) == "ok");
        assert!(!accepted, "byte {i}");
    }
}

#[test]
fn honors_revoked_serial_ranges() {
    let mut ca = Ca::new("32473.1");
    let cert = [ca.issue("leaf", &server("CN=a", 1)).unwrap()];
    let min_serial = b"\x02\x07\x01\0\0\0\0\0\0";
    let with_min = |min| Certificate::from_der(&replace(ca.cert[0].as_der(), min_serial, min));
    assert!(with_min(b"\x02\x07\0\xff\0\0\0\0\0").is_err());
    ca.cert = [with_min(b"\x02\x07\x01\0\0\0\0\0\x02").unwrap()];
    assert!(ca.verify(&cert, &[]).contains("revoked range"));

    let stored = ca.stored.clone();
    assert!(ca.issue("leaf", &server("CN=b", 1)).is_err());
    assert_eq!(ca.stored, stored);
}

#[test]
fn keeps_merkle_tree_and_direct_signing_apart() {
    let mut ca = Ca::new("32473.1");
    let leaf_key = key("leaf");
    let direct = issue(
        &ca.key,
        &ca.cert[0],
        leaf_key.public_key(),
        &server("CN=a", 1),
    );
    assert!(matches!(direct, Err(Error::Mtc(_))));

    // A certificate that the CA key signed directly.
    let proof_algorithm = b"\x30\x0a\x06\x08\x2b\x06\x01\x05\x05\x07\x06\x43";
    let logged = tbs(&ca.issue("leaf", &server("CN=a", 1)).unwrap());
    let at = logged
        .windows(12)
        .position(|w| w == proof_algorithm)
        .unwrap();
    let ml_dsa = Algorithm::MlDsa87.identifier().to_der().unwrap();
    let body = [&logged[4..at], &ml_dsa, &logged[at + 12..]].concat();
    let signed_tbs = der::asn1::AnyRef::new(der::Tag::Sequence, &body).unwrap();
    let der = sign_envelope(&signed_tbs.to_der().unwrap(), &ca.key, &mut SysRng).unwrap();
    let result = ca.verify(&[Certificate::from_der(&der).unwrap()], &[]);
    assert!(
        result.contains("must not sign certificates directly"),
        "{result}"
    );

    // An unsigned CA certificate only counts if it is itself trusted.
    let mut other = Ca::new("32473.2");
    let cert = other.issue("leaf", &server("CN=a", 1)).unwrap();
    assert!(
        ca.verify(&[cert, other.cert[0].clone()], &[])
            .contains("no trust anchor")
    );
    assert_eq!(ca.verify(&ca.cert, &[]), "ok");

    // A conventional CA below a Merkle Tree CA works as usual.
    let unconstrained = template("CN=Sub", Usage::Ca { path_len: None }, 5);
    assert!(matches!(
        ca.issue("ca", &unconstrained),
        Err(Error::PathLen)
    ));
    let sub_template = template("CN=Sub", Usage::Ca { path_len: Some(0) }, 5);
    let sub = ca.issue("ca", &sub_template).unwrap();
    let leaf = issue(&key("ca"), &sub, leaf_key.public_key(), &server("CN=b", 1)).unwrap();
    assert_eq!(ca.verify(&[leaf, sub], &[]), "ok");
}

#[test]
fn checks_the_ca_certificate() {
    let mut ca = Ca::new("32473.1");
    let unsigned = b"\x30\x0a\x06\x08\x2b\x06\x01\x05\x05\x07\x06\x24";
    let der = ca.cert[0].as_der().to_vec();

    // Signed by a conventional key, with a non-empty signature, or without the extension.
    let signed = sign_envelope(&tbs(&ca.cert[0]), &ca.key, &mut SysRng).unwrap();
    let algorithm = Decode::from_der(unsigned).unwrap();
    let non_empty = encode_envelope(&tbs(&ca.cert[0]), algorithm, &[0]).unwrap();
    let extension = b"\x2b\x06\x01\x05\x05\x07\x01\x26";
    let other = replace(&der, extension, b"\x2b\x06\x01\x05\x05\x07\x01\x27");
    for (der, expected) in [
        (signed, "must be unsigned"),
        (non_empty, "must be empty"),
        (other, "id-alg-unsigned is not allowed"),
    ] {
        let error = Certificate::from_der(&der).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }

    // pathLenConstraint applies, and the key identifier is optional. Shrink the
    // latter into an unknown extension to make room for the former.
    let sub_template = template("CN=Sub", Usage::Ca { path_len: Some(0) }, 5);
    let sub = ca.issue("ca", &sub_template).unwrap();
    let leaf_key = key("leaf");
    let leaf = issue(&key("ca"), &sub, leaf_key.public_key(), &server("CN=b", 1)).unwrap();
    let extensions = |constraints: &[u8], key_id: &[u8]| {
        let key_usage = b"\x30\x0e\x06\x03\x55\x1d\x0f\x01\x01\xff\x04\x04\x03\x02\x01\x06";
        [constraints, key_usage, key_id].concat()
    };
    let before = extensions(
        b"\x30\x0f\x06\x03\x55\x1d\x13\x01\x01\xff\x04\x05\x30\x03\x01\x01\xff",
        b"\x30\x0d\x06\x03\x55\x1d\x0e\x04\x06\x04\x04\x81\xfd\x59\x01",
    );
    let after = extensions(
        b"\x30\x12\x06\x03\x55\x1d\x13\x01\x01\xff\x04\x08\x30\x06\x01\x01\xff\x02\x01\0",
        b"\x30\x0a\x06\x03\x2a\x03\x04\x04\x03\x04\x01\0",
    );
    ca.cert = [Certificate::from_der(&replace(&der, &before, &after)).unwrap()];
    assert_eq!(ca.verify(std::slice::from_ref(&sub), &[]), "ok");
    assert!(ca.verify(&[leaf, sub], &[]).contains("pathLenConstraint"));
}

#[test]
fn nothing_is_logged_or_signed_on_failure() {
    let mut ca = Ca::new("32473.1");
    let empty = ca.stored.clone();
    assert!(matches!(
        ca.issue("leaf", &server("CN=a", 180)),
        Err(Error::Lifetime)
    ));
    assert!(matches!(
        ca.issue("leaf", &server("CN=a", 91)),
        Err(Error::Validity { .. })
    ));
    let no_purpose = Usage::EndEntity { purposes: vec![] };
    assert!(ca.issue("leaf", &template("CN=a", no_purpose, 1)).is_err());
    assert_eq!(ca.stored, empty);

    // Names that only fit without the cosignature, and the CA's own key.
    let mut large = server("CN=a", 1);
    large.subject.alt_names = vec![AltName::Dns("a".repeat(48)); 550];
    assert!(matches!(ca.issue("leaf", &large), Err(Error::Encoding(_))));
    assert!(matches!(
        ca.issue("root", &server("CN=a", 1)),
        Err(Error::Key(_))
    ));
    assert_eq!(ca.stored, empty);

    let (mut log, leaf_key, template) = (ca.log(), key("leaf"), server("CN=a", 1));
    let mut issue = |result: io::Result<()>| {
        log.issue(
            &ca.key,
            &ca.cert[0],
            leaf_key.public_key(),
            &template,
            |_| result,
        )
    };
    assert!(matches!(
        issue(Err(io::Error::other("disk full"))),
        Err(Error::Io(_))
    ));
    assert!(matches!(issue(Ok(())), Err(Error::Mtc(_))));
    assert!(log.add_landmark(|_| Ok(())).is_err());

    ca.stored = Ca::new("32473.2").stored;
    assert!(ca.issue("leaf", &template).is_err());

    let id = "32473.1".parse().unwrap();
    let too_long = create_ca(ca.key.public_key(), &id, NOW, NOW + 180 * DAY);
    assert!(matches!(too_long, Err(Error::Lifetime)));
}

#[test]
fn rejects_damaged_logs_and_subtree_files() {
    let mut ca = Ca::new("32473.1");
    ca.issue("leaf", &server("CN=a", 1)).unwrap();
    ca.add_landmark();
    let good = &ca.stored;
    let entry = good.lines().nth(1).unwrap();
    for bad in [
        String::new(),
        good.trim_end().to_owned(),
        good.replace(" 1\n", " 0\n"),
        good.replace("landmark 1", "landmark 2"),
        good.replace("entry AAAAA", "entry AAAAB"),
        good.replace("entry ", "entry  "),
        format!("{good}{good}"),
        format!("{good}{entry}\n"),
        good.replace(" 1\n", " 2\n"),
        // notBefore, which nothing but the checksum covers.
        good.replace("zMDAxMDEwMDAw", "zMDAxMDEwMDAx"),
        format!("{good}landmark 1 {}\n", NOW + DAY),
    ] {
        assert!(Log::read(bad.as_bytes()).is_err(), "{bad}");
    }

    let line = ca.log().active_subtrees(NOW).unwrap()[0].to_string();
    for bad in [
        line.replace(" 0 1 ", " 1 3 "),
        line.replace(" 0 1 ", " 0 01 "),
        line.replace(" 0 1 ", " 0 281474976710656 "),
        line.replace('=', "A"),
        format!("{line} extra"),
        "require-cosigners all group".into(),
    ] {
        assert!(TrustedSubtree::parse_all(bad.as_bytes()).is_err(), "{bad}");
    }
}
