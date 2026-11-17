#![no_main]
use std::sync::LazyLock;

use libfuzzer_sys::fuzz_target;
use pqcert::{Certificate, verify_chain};

static ROOT: LazyLock<[Certificate; 1]> = LazyLock::new(|| {
    [Certificate::parse(include_bytes!("../../testdata/rfc9881/ml-dsa-87.crt")).unwrap()]
});

// The root is the only conforming certificate its key has signed, so no other
// byte string may verify.
fuzz_target!(|data: &[u8]| {
    if let Ok(cert) = Certificate::from_der(data)
        && verify_chain(&[cert], &*ROOT, 1_893_456_000).is_ok()
    {
        assert_eq!(data, ROOT[0].as_der());
    }
});
