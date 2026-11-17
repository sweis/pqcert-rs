#![no_main]
use std::sync::LazyLock;

use libfuzzer_sys::{arbitrary, fuzz_target};
use pqcert::der::asn1::ObjectIdentifier;
use pqcert::{
    AltName, MAX_LIFETIME_DAYS, PrivateKey, Request, Subject, Template, Usage, parse_name,
    self_sign, verify_chain,
};

static KEY: LazyLock<PrivateKey> =
    LazyLock::new(|| PrivateKey::parse(include_bytes!("../../testdata/openssl/root.key")).unwrap());

#[derive(Debug, arbitrary::Arbitrary)]
struct Input<'a> {
    name: &'a str,
    dns: Vec<String>,
    email: Vec<String>,
    uri: Vec<String>,
    purposes: Option<Vec<u8>>,
    path_len: Option<u8>,
    not_before: u64,
    seconds: i32,
}

// Whatever the generators produce must be accepted by the verifiers and must
// say what was asked for.
fuzz_target!(|input: Input<'_>| {
    let Ok(name) = parse_name(input.name) else {
        return;
    };
    let alt_names = (input.dns.into_iter().map(AltName::Dns))
        .chain(input.email.into_iter().map(AltName::Email))
        .chain(input.uri.into_iter().map(AltName::Uri))
        .collect();
    let purpose = |arc: u8| ObjectIdentifier::from_arcs([1, 3, 6, 1, 5, 5, 7, 3, arc.into()]);
    let template = Template {
        subject: Subject { name, alt_names },
        usage: match input.purposes {
            Some(arcs) => Usage::EndEntity {
                purposes: arcs.into_iter().flat_map(purpose).collect(),
            },
            None => Usage::Ca {
                path_len: input.path_len,
            },
        },
        not_before: input.not_before,
        not_after: (input.not_before)
            .saturating_add_signed(i64::from(input.seconds) % (365 * 86_400)),
    };

    if let Ok(request) = Request::new(&KEY, &template.subject, &template.usage) {
        assert_eq!(*request.subject(), template.subject);
    }
    if let Ok(cert) = self_sign(&KEY, &template) {
        assert_eq!(*cert.subject(), template.subject.name);
        assert_eq!(cert.not_before(), template.not_before);
        assert_eq!(cert.not_after(), template.not_after);
        assert!(cert.not_after() - cert.not_before() < MAX_LIFETIME_DAYS * 86_400);
        let chain = [cert];
        verify_chain(&chain, &chain, template.not_after).unwrap();
    }
});
