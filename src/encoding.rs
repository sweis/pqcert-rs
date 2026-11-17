//! PEM framing, strict DER decoding, and the signed envelope that certificates
//! and certificate requests share.

use der::asn1::{AnyRef, BitStringRef};
use der::pem::{self, LineEnding};
use der::{Decode, Encode, Sequence, Tag, Tagged};
use getrandom::rand_core::TryCryptoRng;
use x509_cert::spki::AlgorithmIdentifierRef;
use zeroize::Zeroizing;

use crate::error::{Error, Result, ensure};
use crate::key::{Algorithm, PrivateKey, PublicKey};

/// Upper bound on one DER object. An ML-DSA-87 certificate is about 7.5 KB.
pub const MAX_DER_LEN: usize = 32 * 1024;

/// One DER object and its PEM label, if it came from PEM.
pub struct Block {
    /// The PEM label, or `None` for raw DER input.
    pub label: Option<String>,
    /// The DER bytes. Zeroized on drop because they may hold a private key.
    pub der: Zeroizing<Vec<u8>>,
}

/// Split `input` into DER objects. `input` is either one raw DER SEQUENCE or
/// one or more PEM blocks, optionally preceded by explanatory text.
pub fn decode_blocks(input: &[u8]) -> Result<Vec<Block>> {
    if AnyRef::from_der(input).is_ok_and(|any| any.tag() == Tag::Sequence) {
        let der = Zeroizing::new(input.to_vec());
        return Ok(vec![Block { label: None, der }]);
    }

    let mut blocks = Vec::new();
    let mut rest = input;
    while !rest.trim_ascii().is_empty() {
        let (block, tail) = split_after_pem_end(rest)
            .ok_or_else(|| Error::Encoding("expected DER or a complete PEM block".into()))?;
        let mut decoder = pem::Decoder::new_detect_wrap(block).map_err(pem_error)?;
        let mut der = Zeroizing::new(vec![0; decoder.remaining_len()]);
        decoder.decode(&mut der).map_err(pem_error)?;
        // Server-side metadata that may precede a chain (draft-ietf-tls-trust-anchor-ids).
        if decoder.type_label() != "CERTIFICATE PROPERTIES" {
            let label = Some(decoder.type_label().to_owned());
            blocks.push(Block { label, der });
        }
        rest = tail;
    }
    if blocks.is_empty() {
        return Err(Error::Encoding("input is empty".into()));
    }
    Ok(blocks)
}

/// Like [`decode_blocks`], but every PEM block must carry `label`.
pub(crate) fn decode_labeled(input: &[u8], label: &str) -> Result<Vec<Zeroizing<Vec<u8>>>> {
    decode_blocks(input)?
        .into_iter()
        .map(|block| match block.label {
            Some(found) if found != label => Err(Error::Encoding(format!(
                "expected PEM label {label:?}, found {found:?}"
            ))),
            _ => Ok(block.der),
        })
        .collect()
}

/// Like [`decode_labeled`], but there must be exactly one object.
pub(crate) fn decode_one(input: &[u8], label: &str) -> Result<Zeroizing<Vec<u8>>> {
    let mut blocks = decode_labeled(input, label)?;
    match (blocks.pop(), blocks.is_empty()) {
        (Some(der), true) => Ok(der),
        _ => Err(Error::Encoding(format!("expected a single {label}"))),
    }
}

pub(crate) fn encode_pem(label: &str, der: &[u8]) -> Result<String> {
    pem::encode_string(label, LineEnding::LF, der).map_err(pem_error)
}

fn pem_error(error: pem::Error) -> Error {
    Error::Encoding(error.to_string())
}

/// Split just past the first `-----END <label>-----` boundary.
fn split_after_pem_end(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let label_start = find_end(input, b"-----END ")?;
    let label_len = find_end(input.get(label_start..)?, b"-----")?;
    input.split_at_checked(label_start.checked_add(label_len)?)
}

/// The index just past the first occurrence of `needle`.
fn find_end(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    let start = haystack.windows(needle.len()).position(|w| w == needle)?;
    start.checked_add(needle.len())
}

/// Decode `T` and require that it re-encodes to exactly `der`. The `der` crate
/// tolerates some inputs that are not DER (unsorted SETs, explicit DEFAULT
/// values, unknown keyUsage bits), and normalizing them would let the value we
/// check differ from the value that was signed.
pub(crate) fn decode_canonical<'a, T>(der: &'a [u8]) -> Result<T>
where
    T: Decode<'a, Error = der::Error> + Encode,
{
    if der.len() > MAX_DER_LEN {
        return Err(Error::Encoding(format!("larger than {MAX_DER_LEN} bytes")));
    }
    let value = T::from_der(der)?;
    ensure(value.to_der()? == der, "encoding is not canonical DER")?;
    Ok(value)
}

/// The `SIGNED{ToBeSigned}` structure of RFC 5912.
#[derive(Sequence)]
struct Signed<'a> {
    to_be_signed: AnyRef<'a>,
    algorithm: AlgorithmIdentifierRef<'a>,
    signature: BitStringRef<'a>,
}

/// Sign the DER value `to_be_signed` and wrap it in a signed envelope.
pub(crate) fn sign_envelope(
    to_be_signed: &[u8],
    key: &PrivateKey,
    rng: &mut impl TryCryptoRng,
) -> Result<Vec<u8>> {
    let signature = key.sign(to_be_signed, rng)?;
    encode_envelope(to_be_signed, Algorithm::MlDsa87.identifier(), &signature)
}

pub(crate) fn encode_envelope(
    to_be_signed: &[u8],
    algorithm: AlgorithmIdentifierRef<'_>,
    signature: &[u8],
) -> Result<Vec<u8>> {
    let signed = Signed {
        to_be_signed: AnyRef::from_der(to_be_signed)?,
        algorithm,
        signature: BitStringRef::from_bytes(signature)?,
    };
    Ok(signed.to_der()?)
}

/// Verify the signature on a signed envelope over its exact encoded contents.
pub(crate) fn verify_envelope(der: &[u8], key: &PublicKey) -> Result<()> {
    let signed: Signed<'_> = decode_canonical(der)?;
    Algorithm::require_signature(signed.algorithm)?;
    let signature = signed.signature.as_bytes().ok_or(Error::BadSignature)?;
    key.verify(&signed.to_be_signed.to_der()?, signature)
}

#[cfg(test)]
mod tests {
    use super::*;

    const EMPTY_SEQUENCE: &str = "-----BEGIN X-----\nMAA=\n-----END X-----\n";

    #[test]
    fn decodes_der_and_pem_bundles() {
        assert_eq!(*decode_one(&[0x30, 0], "X").unwrap(), [0x30, 0]);

        let bundle = format!("0 preamble\n{EMPTY_SEQUENCE}text\r\n{EMPTY_SEQUENCE}\n\n");
        assert_eq!(decode_labeled(bundle.as_bytes(), "X").unwrap().len(), 2);
        assert!(decode_one(bundle.as_bytes(), "X").is_err());

        let properties = EMPTY_SEQUENCE.replace('X', "CERTIFICATE PROPERTIES");
        assert!(decode_one((properties + EMPTY_SEQUENCE).as_bytes(), "X").is_ok());
    }

    #[test]
    fn rejects_bad_framing() {
        let cases = [
            String::new(),
            " \n".into(),
            format!("{EMPTY_SEQUENCE}trailing"),
            format!("{EMPTY_SEQUENCE}-----BEGIN X-----\nMAA=\n"),
            EMPTY_SEQUENCE.replace("END X", "END Y"),
            EMPTY_SEQUENCE.replace('X', "Y"),
        ];
        for case in cases {
            assert!(decode_labeled(case.as_bytes(), "X").is_err(), "{case:?}");
        }
    }
}
