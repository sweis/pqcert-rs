//! Runs the stored test vectors through the public API. See testdata/README.md.

#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use pqcert::mtc::TrustedSubtree;
use pqcert::{
    Certificate, Error, PrivateKey, PublicKey, Request, Subject, Template, Usage, issue,
    parse_name, verify_chain, verify_chain_with_subtrees,
};

/// 2030-01-01T00:00:00Z
const NOW: u64 = 1_893_456_000;

fn read(path: &str) -> Vec<u8> {
    std::fs::read(format!("{}/testdata/{path}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn rows(path: &str) -> Vec<Vec<String>> {
    let text = String::from_utf8(read(path)).unwrap();
    let split = |line: &str| line.split('\t').map(str::to_owned).collect();
    text.lines().map(split).collect()
}

fn check<T>(result: Result<T, Error>, expected: &str, case: &str) {
    let actual = result.map_or_else(|e| e.to_string(), |_| "ok".into());
    assert!(
        actual.contains(expected) && (actual == "ok") == (expected == "ok"),
        "{case}: expected {expected:?}, got {actual:?}"
    );
}

fn load_certificates(names: &str) -> Result<Vec<Certificate>, Error> {
    let load = |name| Certificate::parse(&read(&format!("openssl/{name}.crt")));
    names.split(',').map(load).collect()
}

#[test]
fn openssl_certificates() {
    for row in rows("openssl/certificates.tsv") {
        let [anchors, chain, expected] = row.as_slice() else {
            panic!("bad row {row:?}");
        };
        let verify = || {
            let (chain, anchors) = (load_certificates(chain)?, load_certificates(anchors)?);
            verify_chain(&chain, &anchors, NOW).map(drop)
        };
        check(verify(), expected, chain);
    }
}

#[test]
fn openssl_requests() {
    for row in rows("openssl/requests.tsv") {
        let request = Request::parse(&read(&format!("openssl/{}.csr", row[0])));
        check(request, &row[1], &row[0]);
    }
}

#[test]
fn merkle_tree_reference_certificates() {
    let anchors = [Certificate::parse(&read("mtc/ca.crt")).unwrap()];
    let subtrees = TrustedSubtree::parse_all(&read("mtc/subtrees.txt")).unwrap();
    for row in rows("mtc/certificates.tsv") {
        let result = Certificate::parse(&read(&format!("mtc/{}.crt", row[0]))).and_then(|cert| {
            verify_chain_with_subtrees(&[cert], &anchors, &subtrees, NOW).map(drop)
        });
        check(result, &row[1], &row[0]);
    }
}

#[test]
fn rfc_keys() {
    for prefix in ["rfc9881/ml-dsa-87", "rfc9935/ml-kem-1024"] {
        let seed_pem = read(&format!("{prefix}-seed.key"));
        let public_pem = read(&format!("{prefix}.pub"));
        let seed = PrivateKey::parse(&seed_pem).unwrap();
        let both = PrivateKey::parse(&read(&format!("{prefix}-both.key"))).unwrap();

        assert_eq!(seed.to_pem().unwrap().as_bytes(), seed_pem);
        assert_eq!(both.to_pem().unwrap().as_bytes(), seed_pem);
        assert_eq!(seed.public_key().to_pem().unwrap().as_bytes(), public_pem);
        assert_eq!(*seed.public_key(), PublicKey::parse(&public_pem).unwrap());

        let expanded = PrivateKey::parse(&read(&format!("{prefix}-expanded.key")));
        check(expanded, "without a seed", prefix);

        // The RFCs only give inconsistent keys for the smallest parameter
        // sets, so corrupt the last byte of the expanded key instead.
        let blocks = pqcert::decode_blocks(&read(&format!("{prefix}-both.key"))).unwrap();
        let mut der = blocks[0].der.to_vec();
        *der.last_mut().unwrap() ^= 1;
        check(PrivateKey::from_der(&der), "does not match", prefix);
    }
    let weaker = PrivateKey::parse(&read("rfc9881/ml-dsa-44-seed.key"));
    check(weaker, "not allowed", "ml-dsa-44");
}

#[test]
fn rfc_certificates() {
    let root = [Certificate::parse(&read("rfc9881/ml-dsa-87.crt")).unwrap()];
    verify_chain(&root, &root, NOW).unwrap();

    for (path, expected) in [
        ("rfc9881/ml-dsa-44.crt", "not allowed"),
        ("rfc9881/ml-dsa-65.crt", "not allowed"),
        // Valid under RFC 9935, but the CNSA 2.0 profile is stricter.
        ("rfc9935/ml-kem-1024.crt", "must have extendedKeyUsage"),
    ] {
        check(Certificate::parse(&read(path)), expected, path);
    }
}

#[test]
fn every_single_byte_change_is_rejected() {
    let anchors = load_certificates("root").unwrap();
    let original = load_certificates("ca").unwrap()[0].as_der().to_vec();
    // Cover all the structure, and a sample of the key and signature bytes.
    let structure = |i: usize| i < 200 || (2700..2900).contains(&i) || i + 100 > original.len();
    for i in (0..original.len()).filter(|&i| structure(i) || i % 50 == 0) {
        let mut der = original.clone();
        der[i] ^= 1;
        let result = Certificate::from_der(&der)
            .and_then(|cert| verify_chain(&[cert], &anchors, NOW).map(drop));
        assert!(result.is_err(), "byte {i}");
    }
}

#[test]
fn chain_length_is_bounded() {
    let key = PrivateKey::parse(&read("openssl/root.key")).unwrap();
    let anchors = load_certificates("root").unwrap();
    let mut chain = anchors.clone();
    while chain.len() <= pqcert::MAX_CHAIN_LEN {
        let name = parse_name(&format!("CN={}", chain.len())).unwrap();
        let template = Template {
            subject: Subject {
                name,
                alt_names: Vec::new(),
            },
            usage: Usage::Ca { path_len: None },
            not_before: NOW,
            not_after: NOW,
        };
        let cert = issue(&key, &chain[0], key.public_key(), &template).unwrap();
        chain.insert(0, cert);
    }
    verify_chain(&chain[1..], &anchors, NOW).unwrap();
    check(verify_chain(&chain, &anchors, NOW), "too long", "long");
    check(verify_chain(&[], &anchors, NOW), "empty", "empty");
}
