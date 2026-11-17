#![no_main]
use libfuzzer_sys::fuzz_target;
use pqcert::der::{Decode, pem};
use pqcert::x509_cert::{self, request::CertReq};
use pqcert::{Certificate, Extensions, PrivateKey, PublicKey, Request};
use pqcert::{decode_blocks, requested_extensions};
use pqcert_fuzz::skeleton::expand_unsigned;
use pqcert_fuzz::use_der_mutator;

use_der_mutator!();

fuzz_target!(|data: &[u8]| {
    check_pem(data);
    check(data);
    if let Some(der) = expand_unsigned(data) {
        check(&der);
    }
});

/// The decoder must not skip or invent anything between the boundaries.
fn check_pem(data: &[u8]) {
    let without_eol = |text: &[u8]| -> Vec<_> {
        let bytes = text.iter().copied();
        bytes.filter(|byte| !b"\r\n".contains(byte)).collect()
    };
    let text = without_eol(data);
    let mut rest = text.as_slice();
    for block in decode_blocks(data).unwrap_or_default() {
        if let Some(label) = block.label {
            let pem = pem::encode_string(&label, pem::LineEnding::LF, &block.der).unwrap();
            let pem = without_eol(pem.as_bytes());
            let start = rest.windows(pem.len()).position(|window| window == pem);
            rest = &rest[start.unwrap() + pem.len()..];
        }
    }
}

/// No parser may panic, and whatever they accept must survive a round trip.
fn check(data: &[u8]) {
    for cert in Certificate::parse_all(data).unwrap_or_default() {
        let pem = cert.to_pem().unwrap();
        assert_eq!(Certificate::parse(pem.as_bytes()).unwrap(), cert);
    }
    if let Ok(key) = PublicKey::from_der(data) {
        assert_eq!(key.to_der().unwrap(), data);
    }
    if let Ok(key) = PrivateKey::parse(data) {
        let again = PrivateKey::from_der(&key.to_der().unwrap()).unwrap();
        assert_eq!(again.public_key(), key.public_key());
    }
    let _ = Request::parse(data);

    // What `pqcert inspect` does with input that does not conform.
    if let Ok(cert) = x509_cert::Certificate::from_der(data) {
        let tbs = cert.tbs_certificate();
        let extensions = Extensions::decode(tbs.extensions().map_or(&[], Vec::as_slice));
        let _ = format!("{} {} {extensions:?}", tbs.subject(), tbs.issuer());
        let _ = format!("{} {}", tbs.validity().not_before, tbs.validity().not_after);
    }
    if let Ok(request) = CertReq::from_der(data) {
        let extensions = requested_extensions(&request.info);
        let _ = format!("{} {extensions:?}", request.info.subject);
    }
}
