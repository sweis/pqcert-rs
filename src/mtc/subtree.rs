//! Trusted subtrees (section 7.4).

use std::fmt;
use std::ops::Range;

use base64ct::{Base64, Encoding};

use super::tree::is_valid_subtree;
use super::{Hash, MAX_TREE_SIZE, TrustAnchorId, parse_decimal};
use crate::error::{Error, Result};

/// A subtree hash that the verifier trusts without a cosignature. It must be
/// distributed with the same care as a trust anchor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrustedSubtree {
    pub(super) ca: TrustAnchorId,
    pub(super) log_number: u16,
    pub(super) range: Range<u64>,
    pub(super) hash: Hash,
}

impl TrustedSubtree {
    /// Parse lines of the form `trusted-subtree CA LOG START END HASH`, as used
    /// by the draft's reference code. Blank lines and `#` comments are ignored.
    pub fn parse_all(input: &[u8]) -> Result<Vec<Self>> {
        const INVALID: Error = Error::Mtc("expected \"trusted-subtree CA LOG START END HASH\"");
        let lines = std::str::from_utf8(input).map_err(|_| INVALID)?.lines();
        lines
            .map(str::trim)
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
            .map(|line| Self::parse_line(line).ok_or(INVALID))
            .collect()
    }

    fn parse_line(line: &str) -> Option<Self> {
        let fields: Vec<_> = line.split_whitespace().collect();
        let ["trusted-subtree", ca, log_number, start, end, hash] = fields.as_slice() else {
            return None;
        };
        let range = parse_decimal(start)?..parse_decimal(end)?;
        let is_valid = is_valid_subtree(&range) && range.end <= MAX_TREE_SIZE;
        is_valid.then_some(Self {
            ca: ca.parse().ok()?,
            log_number: parse_decimal(log_number)?,
            range,
            hash: Base64::decode_vec(hash).ok()?.as_slice().try_into().ok()?,
        })
    }
}

impl fmt::Display for TrustedSubtree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Range { start, end } = self.range;
        let hash = Base64::encode_string(&self.hash);
        let (ca, log_number) = (&self.ca, self.log_number);
        write!(f, "trusted-subtree {ca} {log_number} {start} {end} {hash}")
    }
}
