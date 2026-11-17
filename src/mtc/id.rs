//! Trust anchor IDs (draft-ietf-tls-trust-anchor-ids-07 section 4).

use std::fmt;
use std::str::FromStr;

use der::asn1::{Any, ObjectIdentifier};
use der::{Decode, Encode, Tag, Tagged};
use x509_cert::attr::AttributeTypeAndValue;
use x509_cert::name::{Name, RelativeDistinguishedName};

use super::parse_decimal;
use crate::error::{Error, Result};

pub(crate) const ID_RDNA_TRUST_ANCHOR_ID: ObjectIdentifier =
    ObjectIdentifier::new_unwrap("1.3.6.1.5.5.7.25.3");

const MAX_LEN: usize = 32;
const INVALID: Error = Error::Mtc("invalid trust anchor ID");

/// An OID relative to `1.3.6.1.4.1`, such as `32473.1`. Components are limited
/// to 64 bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustAnchorId(Vec<u64>);

impl TrustAnchorId {
    /// Parse the binary representation.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let components = bytes
            .split_inclusive(|byte| byte & 0x80 == 0)
            .map(|digits| {
                digits.iter().try_fold(0u64, |value, digit| {
                    value.checked_mul(128)?.checked_add((digit & 0x7f).into())
                })
            });
        let id = Self(components.collect::<Option<_>>().ok_or(INVALID)?);
        // Re-encoding catches leading zeros and a truncated last component.
        let is_valid = (1..=MAX_LEN).contains(&bytes.len()) && id.to_bytes() == bytes;
        is_valid.then_some(id).ok_or(INVALID)
    }

    /// The binary representation: base-128 components, most significant digit first.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for &component in self.0.iter().rev() {
            let [.., low] = component.to_be_bytes();
            bytes.push(low & 0x7f);
            let mut rest = component >> 7;
            while rest > 0 {
                let [.., low] = rest.to_be_bytes();
                bytes.push(low | 0x80);
                rest >>= 7;
            }
        }
        bytes.reverse();
        bytes
    }

    pub(crate) fn from_attribute_value(value: &Any) -> Result<Self> {
        if value.tag() != Tag::RelativeOid {
            return Err(INVALID);
        }
        Self::from_bytes(value.value())
    }

    /// Parse the distinguished name form, which has exactly one attribute.
    pub fn from_name(name: &Name) -> Result<Self> {
        match name.iter().collect::<Vec<_>>().as_slice() {
            [attribute] if attribute.oid == ID_RDNA_TRUST_ANCHOR_ID => {
                Self::from_attribute_value(&attribute.value)
            }
            _ => Err(Error::Mtc("name is not a trust anchor ID")),
        }
    }

    /// The distinguished name form.
    pub fn to_name(&self) -> Result<Name> {
        let value = Any::new(Tag::RelativeOid, self.to_bytes())?;
        single_attribute_name(ID_RDNA_TRUST_ANCHOR_ID, value)
    }
}

pub(super) fn single_attribute_name(oid: ObjectIdentifier, value: Any) -> Result<Name> {
    let rdn = RelativeDistinguishedName::try_from(vec![AttributeTypeAndValue { oid, value }])?;
    Ok(Name::from_der(&vec![rdn].to_der()?)?)
}

impl FromStr for TrustAnchorId {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self> {
        let components = text.split('.').map(parse_decimal).collect::<Option<_>>();
        Self::from_bytes(&Self(components.ok_or(INVALID)?).to_bytes())
    }
}

impl fmt::Display for TrustAnchorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let components: Vec<_> = self.0.iter().map(u64::to_string).collect();
        f.write_str(&components.join("."))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_the_draft_example() {
        let id: TrustAnchorId = "32473.1".parse().unwrap();
        assert_eq!(id.to_bytes(), [0x81, 0xfd, 0x59, 0x01]);
        let name = id.to_name().unwrap();
        assert_eq!(name.to_string(), "1.3.6.1.5.5.7.25.3=#0d0481fd5901");
        assert_eq!(TrustAnchorId::from_name(&name).unwrap(), id);
    }

    #[test]
    fn rejects_invalid_ids() {
        let longest = ["1"; 32].join(".");
        for text in ["0", "18446744073709551615", &longest] {
            assert_eq!(text.parse::<TrustAnchorId>().unwrap().to_string(), text);
        }
        let too_long = format!("{longest}.1");
        for text in ["", "1.", "01", "+1", "a", "18446744073709551616", &too_long] {
            assert!(text.parse::<TrustAnchorId>().is_err(), "{text}");
        }
        let overflow = [[0x82].as_slice(), &[0x80; 8], &[0]].concat();
        for bytes in [&[][..], &[0x80, 1], &[1, 0x81], &overflow] {
            assert!(TrustAnchorId::from_bytes(bytes).is_err(), "{bytes:x?}");
        }
    }
}
