use der::asn1::ObjectIdentifier;
use thiserror::Error;

/// Result type used throughout the crate.
pub type Result<T> = std::result::Result<T, Error>;

/// Everything that can go wrong.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum Error {
    /// The input is not well-formed DER.
    #[error("malformed DER: {0}")]
    Der(#[from] der::Error),

    /// The input is not well-formed PEM, or is too large or ambiguous.
    #[error("malformed input: {0}")]
    Encoding(String),

    /// The algorithm is not part of CNSA 2.0.
    #[error("algorithm {} is not allowed by CNSA 2.0", crate::oid_name(.0))]
    UnsupportedAlgorithm(ObjectIdentifier),

    /// The key is malformed or cannot be used for this operation.
    #[error("invalid key: {0}")]
    Key(&'static str),

    /// A name supplied by the caller could not be parsed.
    #[error("invalid name: {0}")]
    Name(String),

    /// The certificate or request breaks a rule of the CNSA 2.0 profile or RFC 5280.
    #[error("profile violation: {0}")]
    Profile(&'static str),

    /// The certificate has an extension that a verifier must process and we do not.
    #[error("unsupported extension {}", crate::oid_name(.0))]
    UnsupportedExtension(ObjectIdentifier),

    /// The signature does not verify.
    #[error("signature verification failed")]
    BadSignature,

    /// The certificates do not form a valid path to a trust anchor.
    #[error("invalid path: {0}")]
    Path(&'static str),

    /// The verification time is outside a certificate's validity period.
    #[error("certificate {subject:?} is only valid from {not_before} to {not_after}")]
    Validity {
        /// Subject of the offending certificate.
        subject: String,
        /// Start of its validity period.
        not_before: der::DateTime,
        /// End of its validity period.
        not_after: der::DateTime,
    },

    /// The requested validity period exceeds [`crate::MAX_LIFETIME_DAYS`].
    #[error(
        "certificates may be valid for at most {} days",
        crate::MAX_LIFETIME_DAYS
    )]
    Lifetime,

    /// The requested path length is missing or exceeds [`crate::MAX_PATH_LEN`].
    #[error(
        "a subordinate CA needs a path length of at most {}",
        crate::MAX_PATH_LEN
    )]
    PathLen,

    /// A Merkle Tree Certificate, CA or log is invalid.
    #[error("Merkle tree certificate: {0}")]
    Mtc(&'static str),

    /// Reading or writing an issuance log failed.
    #[error("issuance log: {0}")]
    Io(#[from] std::io::Error),

    /// The operating system's random number generator failed.
    #[error("random number generator failed: {0}")]
    Rng(#[from] getrandom::Error),

    /// Signing failed.
    #[error("signing failed")]
    Signing,
}

/// Fail with [`Error::Profile`] unless `condition` holds.
pub(crate) fn ensure(condition: bool, rule: &'static str) -> Result<()> {
    condition.then_some(()).ok_or(Error::Profile(rule))
}
