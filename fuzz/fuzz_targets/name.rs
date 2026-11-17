#![no_main]
use libfuzzer_sys::fuzz_target;
use pqcert::der::Encode;
use pqcert::{AltName, parse_name};
use pqcert_fuzz::name::require_unambiguous;
use pqcert_fuzz::{require, tlv};

/// An octet of a name, and whether it was escaped.
type Token = (u8, bool);

fuzz_target!(|text: &str| {
    check_name(text);
    check_alt_name(text);
});

fn check_name(text: &str) {
    let Ok(name) = parse_name(text) else {
        return;
    };
    tlv::require_der(tlv::parse_one(&name.to_der().unwrap()).unwrap());
    require_unambiguous(&name);

    let tokens = unescape(text.as_bytes());
    let expected: Vec<_> = tokens.rsplit(|&token| token == (b',', false)).collect();
    assert_eq!(name.len(), expected.len());
    for (rdn, expected) in name.iter_rdn().zip(expected) {
        let expected = expected.split(|&token| token == (b'+', false));
        let mut expected: Vec<_> = expected.map(attribute_value).collect();
        let mut actual: Vec<_> = rdn.iter().map(|a| a.value.value().to_vec()).collect();
        expected.sort();
        actual.sort();
        assert_eq!(actual, expected);
    }
}

fn unescape(mut text: &[u8]) -> Vec<Token> {
    let mut tokens = Vec::new();
    loop {
        let (token, rest) = match text {
            [] => return tokens,
            [b'\\', high, low, rest @ ..] if high.is_ascii_hexdigit() => {
                ((unhex(&[*high, *low])[0], true), rest)
            }
            [b'\\', octet, rest @ ..] => ((*octet, true), rest),
            [b'\\'] => panic!("incomplete escape"),
            [octet, rest @ ..] => ((*octet, false), rest),
        };
        tokens.push(token);
        text = rest;
    }
}

fn attribute_value(attribute: &[Token]) -> Vec<u8> {
    let equals = attribute.iter().position(|&token| token == (b'=', false));
    let mut value = &attribute[equals.unwrap() + 1..];
    let is_blank = |&(octet, escaped): &Token| !escaped && octet.is_ascii_whitespace();
    while let [first, rest @ ..] = value
        && is_blank(first)
    {
        value = rest;
    }
    while let [rest @ .., last] = value
        && is_blank(last)
    {
        value = rest;
    }
    require(
        (value.iter()).all(|&(octet, escaped)| escaped || !b"\";<>".contains(&octet)),
        "RFC 4514 special characters are escaped",
    );
    let octets: Vec<_> = value.iter().map(|&(octet, _)| octet).collect();
    match value.first() {
        Some((b'#', false)) => tlv::parse_one(&unhex(&octets[1..])).unwrap().value.to_vec(),
        _ => octets,
    }
}

fn unhex(digits: &[u8]) -> Vec<u8> {
    let digit = |digit: u8| char::from(digit).to_digit(16).unwrap() as u8;
    let pairs = digits.chunks(2);
    pairs
        .map(|pair| digit(pair[0]) << 4 | digit(pair[1]))
        .collect()
}

fn check_alt_name(text: &str) {
    let Ok(name) = text.parse::<AltName>() else {
        return;
    };
    assert_eq!(name.to_string().parse::<AltName>().unwrap(), name);
    let is_made_of = |text: &str, extra: &str| {
        (text.chars()).all(|c| c.is_ascii_alphanumeric() || extra.contains(c))
    };
    match &name {
        AltName::Ip(_) => return,
        AltName::Dns(dns) => {
            let host = dns.strip_prefix("*.").unwrap_or(dns);
            assert!(is_made_of(host, "-.") && host.split('.').all(|label| !label.is_empty()));
            assert!(host.parse::<std::net::IpAddr>().is_err());
            require(dns.len() <= 253, "DNS names have at most 253 octets");
        }
        AltName::Email(email) => {
            let (local, domain) = email.rsplit_once('@').unwrap();
            assert!(is_made_of(domain, "-."));
            let is_atom = |atom: &str| !atom.is_empty() && is_made_of(atom, "!#$%&'*+-/=?^_`{|}~");
            let is_quoted = local.len() > 1 && local.starts_with('"') && local.ends_with('"');
            require(
                is_quoted || local.split('.').all(is_atom),
                "email addresses follow RFC 5321",
            );
        }
        AltName::Uri(uri) => require(
            is_made_of(uri, "-._~:/?#[]@!$&'()*+,;=%"),
            "URIs only have RFC 3986 characters",
        ),
    }
    assert_eq!(name.to_string(), text);
}
