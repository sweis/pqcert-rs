//! A minimal DER reader and writer.

use crate::require;

pub const BOOLEAN: u8 = 0x01;
pub const INTEGER: u8 = 0x02;
pub const BIT_STRING: u8 = 0x03;
pub const OCTET_STRING: u8 = 0x04;
pub const NULL: u8 = 0x05;
pub const OID: u8 = 0x06;
pub const UTC_TIME: u8 = 0x17;
pub const SEQUENCE: u8 = 0x30;
pub const SET: u8 = 0x31;
pub const CONSTRUCTED: u8 = 0x20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tlv<'a> {
    pub tag: u8,
    pub value: &'a [u8],
    /// The whole encoding, including the tag and length.
    pub raw: &'a [u8],
}

impl<'a> Tlv<'a> {
    /// Only call this on input that pqcert accepted.
    pub fn children(&self) -> Vec<Tlv<'a>> {
        parse(self.value).expect("accepted input is DER")
    }
}

/// Split `input` into elements with one-octet tags and minimal lengths.
pub fn parse(mut input: &[u8]) -> Option<Vec<Tlv<'_>>> {
    let mut elements = Vec::new();
    while let [tag, first, rest @ ..] = input {
        let (len, rest) = match (*first, rest) {
            (0..=0x7f, _) => (usize::from(*first), rest),
            (0x81, [len @ 0x80..=0xff, rest @ ..]) => (usize::from(*len), rest),
            (0x82, [high @ 1..=0xff, low, rest @ ..]) => {
                (usize::from(*high) << 8 | usize::from(*low), rest)
            }
            _ => return None,
        };
        if tag & 0x1f == 0x1f {
            return None;
        }
        let (value, rest) = rest.split_at_checked(len)?;
        let raw = &input[..input.len() - rest.len()];
        elements.push(Tlv {
            tag: *tag,
            value,
            raw,
        });
        input = rest;
    }
    input.is_empty().then_some(elements)
}

pub fn parse_one(input: &[u8]) -> Option<Tlv<'_>> {
    match parse(input)?[..] {
        [one] => Some(one),
        _ => None,
    }
}

pub fn encode(tag: u8, value: &[u8]) -> Vec<u8> {
    let len = value.len().to_be_bytes();
    let significant = &len[len.iter().take_while(|&&byte| byte == 0).count()..];
    let mut out = vec![tag];
    if value.len() < 0x80 {
        out.push(value.len() as u8);
    } else {
        out.push(0x80 | significant.len() as u8);
        out.extend(significant);
    }
    out.extend(value);
    out
}

/// The rules of X.690 sections 8, 10 and 11 that `value` breaks, as far as
/// they do not depend on a schema.
pub fn violations(tag: u8, value: &[u8]) -> Vec<&'static str> {
    let (holds, rule) = match tag {
        BOOLEAN => (matches!(value, [0] | [0xff]), "BOOLEAN is DER"),
        INTEGER => (
            !matches!(value, [] | [0, 0..=0x7f, ..] | [0xff, 0x80..=0xff, ..]),
            "INTEGER is minimal",
        ),
        BIT_STRING => (
            match value {
                [0, ..] => true,
                [unused @ 1..=7, .., last] => last.trailing_zeros() >= (*unused).into(),
                _ => false,
            },
            "BIT STRING padding is zero",
        ),
        NULL => (value.is_empty(), "NULL is empty"),
        OID if value.last().is_none_or(|&last| last >= 0x80) => (false, "OID is complete"),
        OID => {
            let mut arcs = value.split_inclusive(|&octet| octet < 0x80);
            (arcs.all(|arc| arc[0] != 0x80), "OID arcs are minimal")
        }
        _ if tag & CONSTRUCTED == 0 => (true, ""),
        _ => match parse(value) {
            None => (false, "constructed values are DER"),
            Some(children) if tag == SET && !children.is_sorted_by_key(|child| child.raw) => {
                (false, "SET OF is sorted")
            }
            Some(children) => {
                let children = children.iter();
                return children.flat_map(|c| violations(c.tag, c.value)).collect();
            }
        },
    };
    (!holds).then_some(rule).into_iter().collect()
}

pub fn require_der(element: Tlv<'_>) {
    for rule in violations(element.tag, element.value) {
        require(false, rule);
    }
}
