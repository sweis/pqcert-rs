//! Merkle Tree Certificates (draft-ietf-plants-merkle-tree-certs-08). Section
//! numbers in this module refer to that draft.
//!
//! These certificates use ML-DSA-87 cosignatures but are outside the CNSA 2.0
//! profile: the tree uses SHA-256 and the certificate is not signed directly.
//! They are only accepted under a trust anchor that is a Merkle Tree CA.

mod ca;
mod id;
mod log;
mod proof;
mod subtree;
mod tree;

#[cfg(test)]
mod tests;

pub use ca::{MtcCa, create_ca};
pub use id::TrustAnchorId;
pub use log::Log;
pub use proof::{Cosignature, Proof};
pub use subtree::TrustedSubtree;

pub(crate) use ca::{ID_ALG_UNSIGNED, unsigned_issuer};
pub(crate) use id::ID_RDNA_TRUST_ANCHOR_ID;
pub(crate) use proof::{ID_ALG_MTC_PROOF, verify_proof};

/// The tree hash. The draft only assigns an identifier for SHA-256.
type TreeHasher = sha2::Sha256;
type Hash = sha2::digest::Output<TreeHasher>;

/// Indices and tree sizes are 48-bit values (section 5.2).
const INDEX_BITS: u32 = 48;
const MAX_TREE_SIZE: u64 = (1 << INDEX_BITS) - 1;

/// Parse a decimal integer without sign or leading zeros (section 2).
fn parse_decimal<T: std::str::FromStr + ToString>(text: &str) -> Option<T> {
    text.parse().ok().filter(|n: &T| n.to_string() == text)
}
