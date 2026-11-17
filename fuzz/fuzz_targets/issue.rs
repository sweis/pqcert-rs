#![no_main]
use std::net::IpAddr;
use std::sync::LazyLock;

use libfuzzer_sys::{arbitrary, fuzz_target};
use pqcert::der::asn1::ObjectIdentifier;
use pqcert::{
    AltName, Certificate, MAX_LIFETIME_DAYS, MAX_PATH_LEN, PrivateKey, Request, Subject, Template,
    Usage, issue, parse_name, self_sign, verify_chain,
};
use pqcert_fuzz::NOW;
use pqcert_fuzz::model::Cert;
use pqcert_fuzz::skeleton::Expanded;

macro_rules! load {
    ($type:ty, $file:literal) => {
        <$type>::parse(include_bytes!(concat!("../../testdata/openssl/", $file))).unwrap()
    };
}

static KEY: LazyLock<PrivateKey> = LazyLock::new(|| load!(PrivateKey, "root.key"));
static KEM_KEY: LazyLock<PrivateKey> = LazyLock::new(|| load!(PrivateKey, "kem.key"));
static CA_KEY: LazyLock<PrivateKey> = LazyLock::new(|| load!(PrivateKey, "ca.key"));
/// Outlasts the CAs, unlike root.crt.
static ROOT: LazyLock<[Certificate; 1]> =
    LazyLock::new(|| [load!(Certificate, "root-reissued.crt")]);
static CAS: LazyLock<[Certificate; 3]> = LazyLock::new(|| {
    [
        load!(Certificate, "ca.crt"),
        load!(Certificate, "ca-path-len-1.crt"),
        load!(Certificate, "ca-server-only.crt"),
    ]
});

#[derive(Debug, arbitrary::Arbitrary)]
struct Input<'a> {
    name: &'a str,
    dns: Vec<String>,
    email: Vec<String>,
    uri: Vec<String>,
    ip: Vec<IpAddr>,
    purposes: Option<Vec<u8>>,
    path_len: Option<u8>,
    not_before: u64,
    seconds: i32,
    ca: Option<u8>,
    kem: bool,
}

// Whatever the generators produce must be accepted by the verifiers and must
// say what was asked for.
fuzz_target!(|input: Input<'_>| {
    let name = match input.name {
        "" => Default::default(),
        name => parse_name(name).or_else(|_| parse_name("CN=a")).unwrap(),
    };
    let alt_names = (input.dns.into_iter().map(AltName::Dns))
        .chain(input.email.into_iter().map(AltName::Email))
        .chain(input.uri.into_iter().map(AltName::Uri))
        .chain(input.ip.into_iter().map(AltName::Ip))
        .collect();
    let purpose = |arc: u8| ObjectIdentifier::from_arcs([1, 3, 6, 1, 5, 5, 7, 3, arc.into()]);
    let not_before = match input.ca {
        // ca.crt expires almost 2^23 seconds from now.
        Some(_) => NOW + input.not_before % (1 << 23),
        None => input.not_before,
    };
    let template = Template {
        subject: Subject { name, alt_names },
        usage: match input.purposes {
            Some(arcs) => Usage::EndEntity {
                purposes: arcs.into_iter().flat_map(purpose).collect(),
            },
            None => Usage::Ca {
                path_len: input.path_len.map(|len| len % (MAX_PATH_LEN + 2)),
            },
        },
        not_before,
        not_after: not_before.saturating_add_signed(i64::from(input.seconds) % (365 * 86_400)),
    };

    if let Some(ca) = input.ca {
        let ca = &CAS[usize::from(ca) % CAS.len()];
        let key = if input.kem { &KEM_KEY } else { &KEY };
        if let Ok(cert) = issue(&CA_KEY, ca, key.public_key(), &template) {
            check(&cert, &template);
            assert_eq!(cert.public_key(), key.public_key());
            assert_ne!(cert.subject(), cert.issuer());
            let extensions = cert.extensions();
            assert_eq!(extensions.is_ca(), extensions.path_len().is_some());
            let limit = ca.extensions().path_len().unwrap_or(MAX_PATH_LEN + 1);
            assert!(extensions.path_len() < Some(limit));
            verify_chain(&[cert, ca.clone()], &*ROOT, template.not_after).unwrap();
        }
        return;
    }
    if let Ok(request) = Request::new(&KEY, &template.subject, &template.usage) {
        assert_eq!(*request.subject(), template.subject);
    }
    if let Ok(cert) = self_sign(&KEY, &template) {
        check(&cert, &template);
        let chain = [cert];
        verify_chain(&chain, &chain, template.not_after).unwrap();
    }
});

fn check(cert: &Certificate, template: &Template) {
    assert_eq!(*cert.subject(), template.subject.name);
    assert_eq!(cert.not_before(), template.not_before);
    assert_eq!(cert.not_after(), template.not_after);
    assert!(cert.not_after() - cert.not_before() < MAX_LIFETIME_DAYS * 86_400);

    let extensions = cert.extensions();
    let usage = match extensions.purposes() {
        Some(purposes) => Usage::EndEntity {
            purposes: purposes.to_vec(),
        },
        None => Usage::Ca {
            path_len: extensions.path_len(),
        },
    };
    assert_eq!(usage, template.usage);
    assert_eq!(extensions.is_ca(), matches!(usage, Usage::Ca { .. }));

    let names = extensions.subject_alt_name.iter();
    let names = names.flat_map(|names| &names.value.0);
    let names: Vec<_> = names
        .map(|name| AltName::from_general_name(name).unwrap().unwrap())
        .collect();
    assert_eq!(names, template.subject.alt_names);

    // The model checks the encoding.
    let der = cert.as_der().to_vec();
    Cert::new(&Expanded { der, signer: None });
}
