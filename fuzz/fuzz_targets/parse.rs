#![no_main]
use libfuzzer_sys::fuzz_target;
use pqcert::der::Decode;
use pqcert::x509_cert::{self, request::CertReq};
use pqcert::{Certificate, Extensions, PrivateKey, PublicKey, Request, requested_extensions};

// No parser may panic, and whatever they accept must survive a round trip.
fuzz_target!(|data: &[u8]| {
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
});
