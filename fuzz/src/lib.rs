//! Helpers shared by the fuzz targets. The DER reader and the certificate model
//! do not use the `der` crate, so they serve as an independent oracle.

pub mod model;
pub mod mutate;
pub mod name;
pub mod skeleton;
pub mod tlv;

/// 2030-01-01T00:00:00Z, the time at which the test vectors are verified.
pub const NOW: u64 = 1_893_456_000;

/// Rules that pqcert is known to break. Remove an entry once it is fixed.
const KNOWN_ISSUES: &[&str] = &["a displayed dnQualifier parses", "OID names are unique"];

/// Panic if `rule` does not hold, unless that is already known.
pub fn require(holds: bool, rule: &str) {
    assert!(holds || KNOWN_ISSUES.contains(&rule), "{rule}");
}
