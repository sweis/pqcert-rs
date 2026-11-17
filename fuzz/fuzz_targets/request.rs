#![no_main]
use std::sync::LazyLock;

use libfuzzer_sys::fuzz_target;
use pqcert::der::oid::db::rfc5280::ID_KP_SERVER_AUTH;
use pqcert::{Certificate, PrivateKey, Request, Template, Usage, issue, verify_chain};
use pqcert_fuzz::model::Cert;
use pqcert_fuzz::name::require_unambiguous;
use pqcert_fuzz::skeleton::{Expanded, expand, expand_unsigned};
use pqcert_fuzz::{NOW, tlv, use_der_mutator};

use_der_mutator!();

static ROOT_KEY: LazyLock<PrivateKey> =
    LazyLock::new(|| PrivateKey::parse(include_bytes!("../../testdata/openssl/root.key")).unwrap());
static ROOT: LazyLock<[Certificate; 1]> = LazyLock::new(|| {
    [Certificate::parse(include_bytes!("../../testdata/openssl/root.crt")).unwrap()]
});

// A requester controls its own key, so re-sign each mutated request to reach
// the code behind the signature check. Anything issued must then verify.
fuzz_target!(|data: &[u8]| {
    // Signing is slow, so first drop what fails before the signature check.
    let unsigned = expand_unsigned(data).map(|der| Request::from_der(&der));
    if !matches!(unsigned, Some(Err(pqcert::Error::BadSignature))) {
        assert!(!matches!(unsigned, Some(Ok(_))));
        return;
    }
    let Expanded { der, signer } = expand(data).unwrap();
    let Ok(request) = Request::from_der(&der) else {
        return;
    };
    let info = tlv::parse_one(&der).unwrap().children()[0];
    let [_, subject, key, _] = tlv::parse(info.value).unwrap()[..] else {
        panic!("unexpected CertificationRequestInfo fields");
    };
    assert_eq!(signer, Some(&key.children()[1].value[1..]));
    require_unambiguous(&request.subject().name);

    let template = Template {
        subject: request.subject().clone(),
        usage: Usage::EndEntity {
            purposes: vec![ID_KP_SERVER_AUTH],
        },
        not_before: NOW,
        not_after: NOW,
    };
    if let Ok(cert) = issue(&ROOT_KEY, &ROOT[0], request.public_key(), &template) {
        assert!(!cert.extensions().is_ca());
        let der = cert.as_der().to_vec();
        assert_eq!(Cert::new(&Expanded { der, signer }).subject, subject.raw);
        verify_chain(&[cert], &*ROOT, NOW).unwrap();
    }
});
