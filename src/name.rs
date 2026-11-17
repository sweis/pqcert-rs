//! Distinguished names and subject alternative names.

use std::fmt;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::ops::RangeInclusive;
use std::str::FromStr;

use der::asn1::{Ia5String, Ia5StringRef, ObjectIdentifier, PrintableStringRef, Utf8StringRef};
use der::oid::db::{rfc3280, rfc4519};
use der::{Tag, Tagged};
use x509_cert::attr::AttributeTypeAndValue;
use x509_cert::ext::pkix::name::GeneralName;
use x509_cert::name::Name;

use crate::error::{Error, Result, ensure};
use crate::mtc::{ID_RDNA_TRUST_ANCHOR_ID, TrustAnchorId};

const DIRECTORY_STRING: &[Tag] = &[Tag::PrintableString, Tag::Utf8String];
const PRINTABLE_STRING: &[Tag] = &[Tag::PrintableString];
const IA5_STRING: &[Tag] = &[Tag::Ia5String];

/// String types and lengths in characters from RFC 5280 Appendix A.1.
const ATTRIBUTES: [(ObjectIdentifier, &[Tag], RangeInclusive<usize>); 11] = [
    (rfc4519::COUNTRY_NAME, PRINTABLE_STRING, 2..=2),
    (rfc4519::COMMON_NAME, DIRECTORY_STRING, 1..=64),
    (rfc4519::ORGANIZATION_NAME, DIRECTORY_STRING, 1..=64),
    (rfc4519::ORGANIZATIONAL_UNIT_NAME, DIRECTORY_STRING, 1..=64),
    (rfc4519::TITLE, DIRECTORY_STRING, 1..=64),
    (rfc4519::LOCALITY_NAME, DIRECTORY_STRING, 1..=128),
    (rfc4519::ST, DIRECTORY_STRING, 1..=128),
    (rfc4519::SERIAL_NUMBER, PRINTABLE_STRING, 1..=64),
    (rfc4519::DN_QUALIFIER, PRINTABLE_STRING, 1..=usize::MAX),
    (rfc4519::DOMAIN_COMPONENT, IA5_STRING, 1..=63),
    (rfc3280::EMAIL_ADDRESS, IA5_STRING, 1..=255),
];

/// URL parsers find a host in these URIs even if the slashes are missing.
const HOST_SCHEMES: [&str; 6] = ["file", "ftp", "http", "https", "ws", "wss"];

/// The identity a certificate or request binds to a key.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Subject {
    /// Distinguished name. May be empty if there are alternative names.
    pub name: Name,
    /// Subject alternative names.
    pub alt_names: Vec<AltName>,
}

/// The kinds of subject alternative name that we issue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AltName {
    /// A DNS name, optionally with a leading `*.` label.
    Dns(String),
    /// An IP address.
    Ip(IpAddr),
    /// An email address.
    Email(String),
    /// An absolute URI.
    Uri(String),
}

impl AltName {
    pub(crate) fn to_general_name(&self) -> Result<GeneralName> {
        let ia5 = |text: &str| {
            Ia5String::new(text).map_err(|_| Error::Name(format!("{text:?} is not ASCII")))
        };
        Ok(match self {
            Self::Dns(name) => GeneralName::DnsName(ia5(name)?),
            Self::Ip(address) => GeneralName::from(*address),
            Self::Email(address) => GeneralName::Rfc822Name(ia5(address)?),
            Self::Uri(uri) => GeneralName::UniformResourceIdentifier(ia5(uri)?),
        })
    }

    /// Convert and validate a `GeneralName`. Returns `None` for other kinds of name.
    pub fn from_general_name(name: &GeneralName) -> Result<Option<Self>> {
        Ok(Some(match name {
            GeneralName::DnsName(name) => {
                let host = name.as_str().strip_prefix("*.").unwrap_or(name.as_str());
                ensure(
                    is_dns_name(host) && name.as_str().len() <= 253,
                    "invalid DNS name in subjectAltName",
                )?;
                Self::Dns(name.to_string())
            }
            GeneralName::IpAddress(octets) => Self::Ip(
                parse_ip(octets.as_bytes())
                    .ok_or(Error::Profile("invalid IP address in subjectAltName"))?,
            ),
            GeneralName::Rfc822Name(address) => {
                ensure(
                    is_email(address.as_str()),
                    "invalid email in subjectAltName",
                )?;
                Self::Email(address.to_string())
            }
            GeneralName::UniformResourceIdentifier(uri) => {
                ensure(is_uri(uri.as_str()), "invalid URI in subjectAltName")?;
                Self::Uri(uri.to_string())
            }
            _ => return Ok(None),
        }))
    }
}

impl fmt::Display for AltName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Dns(name) => write!(f, "dns:{name}"),
            Self::Ip(address) => write!(f, "ip:{address}"),
            Self::Email(address) => write!(f, "email:{address}"),
            Self::Uri(uri) => write!(f, "uri:{uri}"),
        }
    }
}

/// Parses the form that `Display` prints, such as `dns:example.com`. The prefix is
/// required because guessing is unsafe: `example.com:443` is a valid URI.
impl FromStr for AltName {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self> {
        let name = match text.split_once(':') {
            Some(("dns", name)) => Some(Self::Dns(name.into())),
            Some(("ip", address)) => address.parse().ok().map(Self::Ip),
            Some(("email", address)) => Some(Self::Email(address.into())),
            Some(("uri", uri)) => Some(Self::Uri(uri.into())),
            _ => None,
        };
        let name = name.ok_or_else(|| {
            Error::Name("expected dns:NAME, ip:ADDRESS, email:ADDRESS or uri:URI".into())
        })?;
        Self::from_general_name(&name.to_general_name()?)?;
        Ok(name)
    }
}

/// Parse an RFC 4514 distinguished name such as `CN=example.com,O=Example,C=US`.
/// Unescaped spaces around separators are ignored.
pub fn parse_name(text: &str) -> Result<Name> {
    let name = normalize(text).and_then(|text| text.parse().ok());
    let name = name.ok_or_else(|| {
        Error::Name(format!(
            "{text:?} is not of the form \"CN=example.com,O=Example,C=US\""
        ))
    })?;
    check_name(&name)?;
    Ok(name)
}

/// Rewrite every escape in hex form and trim around separators. The parser in
/// `x509-cert` splits at the comma in `\\\,` and ignores incomplete escapes, so
/// it must only see input in which every separator is a real one.
fn normalize(text: &str) -> Option<String> {
    let mut hex_escaped = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if "\";<>".contains(c) {
            return None;
        }
        if c != '\\' {
            hex_escaped.push(c);
            continue;
        }
        let first = chars.next()?;
        if first.is_ascii_hexdigit() {
            let second = chars.next().filter(char::is_ascii_hexdigit)?;
            hex_escaped.extend(['\\', first, second]);
        } else if r##" "#+,;<=>\"##.contains(first) {
            hex_escaped.push_str(&format!("\\{:02x}", u32::from(first)));
        } else {
            return None;
        }
    }

    let trim_attribute = |attribute: &str| {
        let (key, value) = attribute.split_once('=')?;
        Some(format!("{}={}", key.trim_ascii(), value.trim_ascii()))
    };
    let trim_rdn = |rdn: &str| {
        let attributes: Option<Vec<_>> = rdn.split('+').map(trim_attribute).collect();
        Some(attributes?.join("+"))
    };
    let rdns: Option<Vec<_>> = hex_escaped.split(',').map(trim_rdn).collect();
    Some(rdns?.join(","))
}

/// Whether a verifier that ignores case, insignificant spaces and string types
/// (RFC 5280 section 7.1) could consider the names equal.
pub(crate) fn names_are_similar(a: &Name, b: &Name) -> bool {
    let fold = |name: &Name| -> Vec<_> {
        let fold_value = |value: &[u8]| -> String {
            let text = String::from_utf8_lossy(value).to_lowercase();
            text.split_whitespace().collect::<Vec<_>>().join(" ")
        };
        let mut attributes: Vec<_> = (name.iter())
            .map(|attribute| (attribute.oid, fold_value(attribute.value.value())))
            .collect();
        attributes.sort();
        attributes
    };
    fold(a) == fold(b)
}

/// Names must be made of non-empty, well-formed strings without control
/// characters, which have been used to confuse relying parties.
pub(crate) fn check_name(name: &Name) -> Result<()> {
    ensure(
        name.iter_rdn().all(|rdn| !rdn.is_empty()),
        "name has an empty RDN",
    )?;
    name.iter().try_for_each(check_attribute)
}

fn check_attribute(attribute: &AttributeTypeAndValue) -> Result<()> {
    let value = &attribute.value;
    if attribute.oid == ID_RDNA_TRUST_ANCHOR_ID {
        return TrustAnchorId::from_attribute_value(value).map(drop);
    }
    let text = match value.tag() {
        Tag::PrintableString => PrintableStringRef::try_from(value).map(|s| s.as_str()).ok(),
        Tag::Utf8String => Utf8StringRef::try_from(value).map(|s| s.as_str()).ok(),
        Tag::Ia5String => Ia5StringRef::try_from(value).map(|s| s.as_str()).ok(),
        _ => None,
    }
    .ok_or(Error::Profile(
        "name attribute is not a valid PrintableString, UTF8String or IA5String",
    ))?;

    ensure(!text.is_empty(), "name attribute is empty")?;
    ensure(
        !text.contains(char::is_control),
        "name attribute has control characters",
    )?;
    let Some((_, tags, length)) = ATTRIBUTES.iter().find(|(oid, ..)| *oid == attribute.oid) else {
        return Ok(());
    };
    ensure(
        tags.contains(&value.tag()),
        "name attribute has the wrong string type",
    )?;
    ensure(
        length.contains(&text.chars().count()),
        "name attribute has the wrong length",
    )
}

/// The preferred name syntax of RFC 1034 section 3.5, as relaxed by RFC 1123.
fn is_dns_name(name: &str) -> bool {
    let is_label = |label: &str| {
        (1..=63).contains(&label.len())
            && is_made_of(label, b"-")
            && !label.starts_with('-')
            && !label.ends_with('-')
    };
    // URL parsers read a name that ends in a decimal or hexadecimal number as an IP address.
    let top_level = name.rsplit('.').next().unwrap_or_default();
    let is_number = match top_level.as_bytes() {
        [b'0', b'x' | b'X', digits @ ..] => digits.iter().all(u8::is_ascii_hexdigit),
        digits => digits.iter().all(u8::is_ascii_digit),
    };
    name.len() <= 253 && name.split('.').all(is_label) && !is_number
}

fn is_made_of(text: &str, punctuation: &[u8]) -> bool {
    (text.bytes()).all(|b| b.is_ascii_alphanumeric() || punctuation.contains(&b))
}

fn is_email(address: &str) -> bool {
    address.split_once('@').is_some_and(|(local, domain)| {
        let is_atom = |atom: &str| !atom.is_empty() && is_made_of(atom, b"!#$%&'*+-/=?^_`{|}~");
        local.len() <= 64 && local.split('.').all(is_atom) && is_dns_name(domain)
    })
}

/// An absolute URI whose host, if it has one, is a DNS name or an IP address.
fn is_uri(uri: &str) -> bool {
    uri.split_once(':').is_some_and(|(scheme, rest)| {
        scheme.starts_with(|c: char| c.is_ascii_alphabetic())
            && is_made_of(scheme, b"+-.")
            && !rest.is_empty()
            && is_made_of(rest, b"-._~:/?#[]@!$&'()*+,;=%")
            && rest.split('%').skip(1).all(starts_with_hex_octet)
            && match rest.strip_prefix("//") {
                Some(after_slashes) => has_valid_host(after_slashes),
                None => !HOST_SCHEMES.iter().any(|s| s.eq_ignore_ascii_case(scheme)),
            }
    })
}

fn starts_with_hex_octet(text: &str) -> bool {
    matches!(text.as_bytes(), [a, b, ..] if a.is_ascii_hexdigit() && b.is_ascii_hexdigit())
}

fn has_valid_host(after_slashes: &str) -> bool {
    let authority = after_slashes
        .split(['/', '?', '#'])
        .next()
        .unwrap_or_default();
    let host_and_port = authority
        .split_once('@')
        .map_or(authority, |(_, rest)| rest);
    let host = match host_and_port.rsplit_once(':') {
        Some((host, port)) if port.bytes().all(|b| b.is_ascii_digit()) => host,
        _ => host_and_port,
    };
    match host.strip_prefix('[').and_then(|h| h.strip_suffix(']')) {
        Some(literal) => literal.parse::<Ipv6Addr>().is_ok(),
        None => is_dns_name(host) || host.parse::<Ipv4Addr>().is_ok(),
    }
}

fn parse_ip(octets: &[u8]) -> Option<IpAddr> {
    let v4 = <[u8; 4]>::try_from(octets).map(IpAddr::from);
    let v6 = <[u8; 16]>::try_from(octets).map(IpAddr::from);
    v4.or(v6).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_names() {
        let name = parse_name(r"CN=a\, b, OU=x+ O=Example,C=US");
        assert_eq!(name.unwrap().to_string(), r"CN=a\, b,OU=x+O=Example,C=US");

        for text in [r"CN=a\\\,O=b", r"CN=\ a\ ", r"CN=\#a\+b\\", "CN=a=b"] {
            let name = parse_name(text).unwrap();
            assert_eq!((name.len(), name.to_string()), (1, text.into()));
        }
        assert_eq!(parse_name(" CN = a , O=b").unwrap().to_string(), "CN=a,O=b");

        let long = format!("CN={}", "x".repeat(65));
        let bad = [
            "",
            "example.com",
            "CN=",
            "CN=a,",
            "C=USA",
            "C=U*",
            r"CN=a\00b",
            r"CN=\ff",
            "CN=#0500",
            "CN=#160161",
            "dnQualifier=a",
            r"CN=a\",
            r"CN=a\4",
            r"CN=a\x",
            "CN=a;b",
            "CN=<a>",
            r#"CN="a""#,
            &long,
        ];
        for text in bad {
            assert!(parse_name(text).is_err(), "{text}");
        }
    }

    #[test]
    fn compares_names_loosely() {
        let similar = |a, b| names_are_similar(&parse_name(a).unwrap(), &parse_name(b).unwrap());
        assert!(similar("CN=My Root", r"CN=\ my   ROOT"));
        assert!(similar("CN=a", "CN=#130161"));
        assert!(!similar("CN=a", "O=a") && !similar("CN=a", "CN=a,O=b"));
    }

    #[test]
    fn validates_alt_names() {
        let check = |name: AltName| AltName::from_general_name(&name.to_general_name()?);
        let good = [
            AltName::Dns("example.com".into()),
            AltName::Dns("*.example.com".into()),
            AltName::Dns("localhost".into()),
            AltName::Dns("xn--bcher-kva.example".into()),
            AltName::Email("a.b+c@example.com".into()),
            AltName::Uri("spiffe://example.com/workload".into()),
            AltName::Uri("https://user@[::1]:8443/?q#f".into()),
            AltName::Uri("https://192.0.2.1".into()),
            AltName::Uri("urn:uuid:1234".into()),
            AltName::Ip("::1".parse().unwrap()),
            AltName::Ip("192.0.2.1".parse().unwrap()),
        ];
        for name in good {
            assert_eq!(name.to_string().parse::<AltName>().unwrap(), name);
            assert_eq!(check(name.clone()).unwrap(), Some(name));
        }
        for text in [
            "",
            "example.com",
            "example.com:443",
            "DNS:a",
            "ip:a",
            "dns:a_b",
        ] {
            assert!(text.parse::<AltName>().is_err(), "{text}");
        }

        let dns = [
            "",
            " ",
            "*",
            "a.*.com",
            "a..com",
            "-a.com",
            "a.com.",
            "a_b.com",
            "a\0.com",
            "192.0.2.1",
            "192.0.2.0x1",
            "bücher.example",
            &format!("*.{}a", "a.".repeat(126)),
        ];
        let email = [
            "a",
            "@a.com",
            "a@",
            "a@b@c.com",
            "a b@c.com",
            "a@*.com",
            "a..b@c.com",
            "<a>@b.com",
            &format!("{}@b.com", "a".repeat(65)),
        ];
        let uri = [
            "/relative",
            "1a:b",
            "a:",
            "a:b c",
            "a://",
            "a:///b",
            "a://b_c",
            "a://[x]",
            "a://b:c",
            "a:<b>",
            "a:%4",
            "a:%zz",
            "a://b@c@d.com",
            "HTTPS:/a_b",
            r"a://b\@c.com",
        ];
        let bad = (dns.map(|s| AltName::Dns(s.into())).into_iter())
            .chain(email.map(|s| AltName::Email(s.into())))
            .chain(uri.map(|s| AltName::Uri(s.into())));
        for name in bad {
            assert!(check(name.clone()).is_err(), "{name}");
        }
    }
}
