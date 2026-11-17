//! A second implementation of path validation, written for clarity. It only
//! reads certificates that pqcert has parsed, and panics on anything odd.

use crate::require;
use crate::skeleton::Expanded;
use crate::tlv::{self, BOOLEAN, INTEGER, OID, Tlv, UTC_TIME, require_der, violations};

/// `NOW` as a GeneralizedTime.
const NOW: &[u8] = b"20300101000000Z";

const SUBJECT_KEY_ID: u8 = 14;
const KEY_USAGE: u8 = 15;
const SUBJECT_ALT_NAME: u8 = 17;
const BASIC_CONSTRAINTS: u8 = 19;
const POLICIES: u8 = 32;
const AUTHORITY_KEY_ID: u8 = 35;
const EXT_KEY_USAGE: u8 = 37;
const PATH_CONSTRAINTS: [u8; 4] = [30, 33, 36, 54];
const ANY_PURPOSE: &[u8] = &[0x55, 0x1d, EXT_KEY_USAGE, 0];
const KEY_CERT_SIGN: u8 = 0x04;
/// digitalSignature and nonRepudiation
const SIGNS: u8 = 0xc0;

pub struct Extension<'a> {
    pub oid: &'a [u8],
    pub critical: bool,
    pub value: &'a [u8],
}

pub struct Cert<'a> {
    der: &'a [u8],
    signer: Option<&'a [u8]>,
    serial: &'a [u8],
    pub issuer: &'a [u8],
    not_before: Vec<u8>,
    not_after: Vec<u8>,
    pub subject: &'a [u8],
    key: &'a [u8],
    pub extensions: Vec<Extension<'a>>,
}

impl<'a> Cert<'a> {
    pub fn new(expanded: &'a Expanded) -> Self {
        let cert = tlv::parse_one(&expanded.der).unwrap();
        require_der(cert);
        let tbs = cert.children()[0].children();
        let [_, serial, _, issuer, validity, subject, key, extensions] = tbs[..] else {
            panic!("unexpected TBSCertificate fields");
        };
        let time = |time: Tlv<'_>| match (time.tag, time.value) {
            (UTC_TIME, [b'5'..=b'9', ..]) => [b"19", time.value].concat(),
            (UTC_TIME, _) => [b"20", time.value].concat(),
            _ => time.value.to_vec(),
        };
        let extension = |extension: Tlv<'a>| {
            let fields = extension.children();
            Extension {
                oid: fields[0].value,
                critical: fields.len() == 3,
                value: fields[fields.len() - 1].value,
            }
        };
        let extensions = extensions.children()[0].children();
        let cert = Self {
            der: &expanded.der,
            signer: expanded.signer,
            serial: serial.value,
            issuer: issuer.raw,
            not_before: time(validity.children()[0]),
            not_after: time(validity.children()[1]),
            subject: subject.raw,
            key: &key.children()[1].value[1..],
            extensions: extensions.into_iter().map(extension).collect(),
        };
        cert.require_sane_extensions();
        cert
    }

    /// The value of the extension 2.5.29.`arc`.
    fn extension(&self, arc: u8) -> Option<Tlv<'a>> {
        let mut extensions = self.extensions.iter();
        let extension = extensions.find(|ext| ext.oid == [0x55, 0x1d, arc])?;
        Some(tlv::parse_one(extension.value).unwrap())
    }

    /// The child with `tag` of the extension 2.5.29.`arc`.
    fn field(&self, arc: u8, tag: u8) -> Option<Tlv<'a>> {
        let mut fields = self.extension(arc)?.children().into_iter();
        fields.find(|field| field.tag == tag)
    }

    fn require_sane_extensions(&self) {
        for ext in &self.extensions {
            let &[0x55, 0x1d, arc] = ext.oid else {
                require(!ext.critical, "critical extensions are understood");
                let is_constraint =
                    matches!(ext.oid, [0x2b, 6, 1, 5, 5, 7, 1, 7 | 8 | 14 | 28 | 29]);
                require(!is_constraint, "no path constraints");
                continue;
            };
            require(!PATH_CONSTRAINTS.contains(&arc), "no path constraints");
            let value = || tlv::parse_one(ext.value).unwrap();
            match arc {
                SUBJECT_KEY_ID | KEY_USAGE | BASIC_CONSTRAINTS | EXT_KEY_USAGE => {
                    require_der(value())
                }
                SUBJECT_ALT_NAME => {
                    general_name_violations(value()).for_each(|r| require(false, r))
                }
                AUTHORITY_KEY_ID => require(
                    (self.field(arc, 0xa1).into_iter())
                        .all(|names| general_name_violations(names).count() == 0),
                    "authorityCertIssuer is DER",
                ),
                // Qualifiers are opaque.
                POLICIES => (value().children().iter()).for_each(|p| require_der(p.children()[0])),
                _ => require(!ext.critical, "critical extensions are understood"),
            }
        }
    }

    fn is_ca(&self) -> bool {
        self.field(BASIC_CONSTRAINTS, BOOLEAN).is_some()
            && self.extension(KEY_USAGE).unwrap().value[1] & KEY_CERT_SIGN != 0
    }

    fn path_len(&self) -> Option<usize> {
        let octets = self.field(BASIC_CONSTRAINTS, INTEGER)?.value.iter();
        Some(octets.fold(0, |len, &octet| len << 8 | usize::from(octet)))
    }

    fn purposes(&self) -> Option<Vec<&'a [u8]>> {
        let purposes = self.extension(EXT_KEY_USAGE)?.children();
        Some(purposes.iter().map(|purpose| purpose.value).collect())
    }

    fn is_self_issued(&self) -> bool {
        self.issuer == self.subject
    }

    fn is_current(&self) -> bool {
        self.not_before.as_slice() <= NOW && NOW <= self.not_after.as_slice()
    }

    fn is_issued_by(&self, ca: &Self) -> bool {
        let value = |tag| Some(self.field(AUTHORITY_KEY_ID, tag)?.value);
        let key_id = ca.extension(SUBJECT_KEY_ID).map(|key_id| key_id.value);
        let directory_name = tlv::encode(0xa4, ca.issuer);
        let names_ca = |names: Tlv<'_>| names.children().iter().any(|n| n.raw == directory_name);
        self.issuer == ca.subject
            && self.signer == Some(ca.key)
            && match (value(0x80), key_id) {
                (Some(authority), Some(subject)) => authority == subject,
                _ => self.der == ca.der,
            }
            && value(0x82).is_none_or(|serial| serial == ca.serial)
            && self.field(AUTHORITY_KEY_ID, 0xa1).is_none_or(names_ca)
    }

    fn allows_purposes_of(&self, target: &Self) -> bool {
        self.purposes().is_none_or(|allowed| {
            let signs = target.extension(KEY_USAGE).unwrap().value[1] & SIGNS != 0;
            let implied = if signs { vec![ANY_PURPOSE] } else { vec![] };
            let wanted = target.purposes().unwrap_or(implied);
            allowed.contains(&ANY_PURPOSE) || wanted.iter().all(|p| allowed.contains(p))
        })
    }
}

fn general_name_violations(names: Tlv<'_>) -> impl Iterator<Item = &'static str> {
    names
        .children()
        .into_iter()
        .flat_map(|name| match name.tag {
            // The value of an otherName is opaque.
            0xa0 => violations(OID, name.children()[0].value),
            0x88 => violations(OID, name.value),
            _ => violations(name.tag, name.value),
        })
}

/// Whether `chain`, which may end with `anchor`, is a valid path from `anchor`.
pub fn is_valid_path(chain: &[Cert<'_>], anchor: &Cert<'_>) -> bool {
    let Some((last, below_last)) = chain.split_last() else {
        return false;
    };
    let below_anchor = if last.der == anchor.der {
        below_last
    } else {
        chain
    };
    let path: Vec<_> = below_anchor.iter().chain([anchor]).collect();
    let cas_below = |index: usize| {
        path[1..index]
            .iter()
            .filter(|c| !c.is_self_issued())
            .count()
    };

    chain.len() <= pqcert::MAX_CHAIN_LEN
        && anchor.is_issued_by(anchor)
        && path.iter().all(|cert| cert.is_current())
        && path.windows(2).all(|pair| pair[0].is_issued_by(pair[1]))
        && path.iter().enumerate().skip(1).all(|(index, ca)| {
            ca.is_ca()
                && ca.allows_purposes_of(path[0])
                && ca.path_len().is_none_or(|len| cas_below(index) <= len)
        })
}

/// RFC 5280 section 6.1: a certificate must not appear twice in a path.
pub fn has_repeats(chain: &[Cert<'_>]) -> bool {
    (1..chain.len()).any(|index| chain[..index].iter().any(|c| c.der == chain[index].der))
}
