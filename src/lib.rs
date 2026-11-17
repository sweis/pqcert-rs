//! Create and validate X.509 certificates that use only CNSA 2.0 algorithms:
//! ML-DSA-87 signatures, and ML-DSA-87 or ML-KEM-1024 subject keys. The [`mtc`]
//! module adds Merkle Tree Certificates.
//!
//! ```
//! use pqcert::{Algorithm, AltName, PrivateKey, Request, Subject, Template, Usage};
//! use pqcert::der::oid::db::rfc5280::ID_KP_SERVER_AUTH;
//!
//! let now = 1_800_000_000;
//!
//! let ca_key = PrivateKey::generate(Algorithm::MlDsa87)?;
//! let ca = pqcert::self_sign(&ca_key, &Template {
//!     subject: Subject { name: pqcert::parse_name("CN=Example Root")?, alt_names: vec![] },
//!     usage: Usage::Ca { path_len: None },
//!     not_before: now,
//!     not_after: now + 90 * 86_400,
//! })?;
//!
//! let key = PrivateKey::generate(Algorithm::MlDsa87)?;
//! let usage = Usage::EndEntity { purposes: vec![ID_KP_SERVER_AUTH] };
//! let subject = Subject {
//!     name: pqcert::parse_name("CN=example.com")?,
//!     alt_names: vec![AltName::Dns("example.com".into())],
//! };
//! let pem = Request::new(&key, &subject, &usage)?.to_pem()?;
//!
//! let request = Request::parse(pem.as_bytes())?;
//! let cert = pqcert::issue(&ca_key, &ca, request.public_key(), &Template {
//!     subject: request.subject().clone(),
//!     usage,
//!     not_before: now,
//!     not_after: now + 86_400,
//! })?;
//!
//! pqcert::verify_chain(&[cert], &[ca], now)?;
//! # Ok::<(), pqcert::Error>(())
//! ```

mod certificate;
mod encoding;
mod error;
mod extensions;
mod issue;
mod key;
pub mod mtc;
mod name;
mod profile;
mod request;
mod verify;

#[cfg(test)]
mod tests;

pub use certificate::Certificate;
pub use encoding::{Block, MAX_DER_LEN, decode_blocks};
pub use error::{Error, Result};
pub use extensions::{Decoded, Extensions, Usage};
pub use issue::{MAX_LIFETIME_DAYS, MAX_PATH_LEN, Template, issue, self_sign};
pub use key::{Algorithm, PrivateKey, PublicKey};
pub use name::{AltName, Subject, parse_name};
pub use request::{Request, requested_extensions};
pub use verify::{MAX_CHAIN_LEN, verify_chain, verify_chain_with_subtrees};

// Re-exported because their types appear in this crate's API.
pub use {der, x509_cert, zeroize::Zeroizing};

/// The registered name of an OID, or its dotted form if unknown.
pub fn oid_name(oid: &der::asn1::ObjectIdentifier) -> String {
    match *oid {
        mtc::ID_ALG_MTC_PROOF => "id-alg-mtcProof".into(),
        mtc::ID_ALG_UNSIGNED => "id-alg-unsigned".into(),
        _ => (der::oid::db::DB.by_oid(oid)).map_or_else(|| oid.to_string(), str::to_owned),
    }
}
