#![no_main]
use std::sync::LazyLock;

use libfuzzer_sys::fuzz_target;
use ml_dsa::{MlDsa87, Signer as _, SigningKey};
use pqcert::der::asn1::{AnyRef, BitStringRef};
use pqcert::der::oid::db::rfc5280::ID_KP_SERVER_AUTH;
use pqcert::der::{Decode, Encode, Tag};
use pqcert::x509_cert::request::CertReq;
use pqcert::{Certificate, PrivateKey, Request, Template, Usage, issue, verify_chain};

const NOW: u64 = 1_893_456_000;

/// The key in testdata/openssl/leaf.key.
static REQUESTER: LazyLock<SigningKey<MlDsa87>> =
    LazyLock::new(|| SigningKey::from_seed(&[4; 32].into()));
static ROOT_KEY: LazyLock<PrivateKey> =
    LazyLock::new(|| PrivateKey::parse(include_bytes!("../../testdata/openssl/root.key")).unwrap());
static ROOT: LazyLock<[Certificate; 1]> = LazyLock::new(|| {
    [Certificate::parse(include_bytes!("../../testdata/openssl/root.crt")).unwrap()]
});

// A requester controls its own key, so re-sign each mutated request to reach
// the code behind the signature check. Anything issued must then verify.
fuzz_target!(|data: &[u8]| {
    let Ok(request) = CertReq::from_der(data) else {
        return;
    };
    let info = request.info.to_der().unwrap();
    let signature = REQUESTER.sign(&info).encode();
    let signature = BitStringRef::from_bytes(&signature)
        .unwrap()
        .to_der()
        .unwrap();
    let body = [info, request.algorithm.to_der().unwrap(), signature].concat();
    let der = AnyRef::new(Tag::Sequence, &body).unwrap().to_der().unwrap();

    let Ok(request) = Request::from_der(&der) else {
        return;
    };
    let Ok(subject) = request.subject() else {
        return;
    };
    let template = Template {
        subject,
        usage: Usage::EndEntity {
            purposes: vec![ID_KP_SERVER_AUTH],
        },
        not_before: NOW,
        not_after: NOW,
    };
    if let Ok(cert) = issue(&ROOT_KEY, &ROOT[0], request.public_key(), &template) {
        assert!(!cert.extensions().is_ca());
        verify_chain(&[cert], &*ROOT, NOW).unwrap();
    }
});
