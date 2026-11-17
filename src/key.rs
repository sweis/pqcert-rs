//! ML-DSA-87 and ML-KEM-1024 keys. This is the only module that calls the
//! cryptographic primitives.

use std::fmt;
use std::str::FromStr;

use der::asn1::{AnyRef, BitStringRef, OctetStringRef};
use der::oid::db::{fips203::ID_ALG_ML_KEM_1024, fips204::ID_ML_DSA_87};
use der::referenced::{OwnedToRef, RefToOwned};
use der::{Decode, Encode, Sequence, Tag, TagNumber, Tagged};
use getrandom::rand_core::TryCryptoRng;
use ml_dsa::{EncodedVerifyingKey, ExpandedSigningKey, MlDsa87, Signature, VerifyingKey};
use ml_kem::{DecapsulationKey1024, EncapsulationKey1024, KeyExport as _};
use pkcs8::PrivateKeyInfoRef;
use sha2::{Digest as _, Sha384};
use subtle::ConstantTimeEq as _;
use x509_cert::spki::{AlgorithmIdentifierRef, SubjectPublicKeyInfoOwned, SubjectPublicKeyInfoRef};
use zeroize::Zeroizing;

use crate::encoding::{decode_canonical, decode_one, encode_pem};
use crate::error::{Error, Result, ensure};

/// RFC 9881 section 3: certificates are signed with the empty context string.
const CONTEXT: &[u8] = b"";

/// Length of an ML-DSA-87 signature.
pub(crate) const SIGNATURE_LEN: usize = 4627;

/// Length of `rho`, which precedes `t1` in an encoded ML-DSA public key.
const ML_DSA_RHO_LEN: usize = 32;

/// The public key algorithms of CNSA 2.0 that may appear in a certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Algorithm {
    /// ML-DSA-87 signatures (FIPS 204, RFC 9881).
    MlDsa87,
    /// ML-KEM-1024 key establishment (FIPS 203, RFC 9935).
    MlKem1024,
}

impl Algorithm {
    const ALL: [Self; 2] = [Self::MlDsa87, Self::MlKem1024];

    /// The name used on the command line.
    pub const fn name(self) -> &'static str {
        match self {
            Self::MlDsa87 => "ml-dsa-87",
            Self::MlKem1024 => "ml-kem-1024",
        }
    }

    const fn seed_len(self) -> usize {
        match self {
            Self::MlDsa87 => 32,
            Self::MlKem1024 => 64,
        }
    }

    pub(crate) const fn identifier(self) -> AlgorithmIdentifierRef<'static> {
        let oid = match self {
            Self::MlDsa87 => ID_ML_DSA_87,
            Self::MlKem1024 => ID_ALG_ML_KEM_1024,
        };
        AlgorithmIdentifierRef {
            oid,
            parameters: None,
        }
    }

    fn from_identifier(identifier: AlgorithmIdentifierRef<'_>) -> Result<Self> {
        let algorithm = Self::ALL
            .into_iter()
            .find(|algorithm| algorithm.identifier().oid == identifier.oid)
            .ok_or(Error::UnsupportedAlgorithm(identifier.oid))?;
        ensure(
            identifier.parameters.is_none(),
            "algorithm parameters must be absent",
        )?;
        Ok(algorithm)
    }

    /// Require that a signature algorithm identifier is ML-DSA-87.
    pub(crate) fn require_signature(identifier: AlgorithmIdentifierRef<'_>) -> Result<()> {
        ensure(
            Self::from_identifier(identifier)? == Self::MlDsa87,
            "signature algorithm must be ML-DSA-87",
        )
    }
}

impl fmt::Display for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl FromStr for Algorithm {
    type Err = Error;

    fn from_str(name: &str) -> Result<Self> {
        Self::ALL
            .into_iter()
            .find(|algorithm| algorithm.name().eq_ignore_ascii_case(name))
            .ok_or(Error::Key("algorithm must be ml-dsa-87 or ml-kem-1024"))
    }
}

/// A validated public key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    algorithm: Algorithm,
    bytes: Vec<u8>,
}

impl PublicKey {
    /// PEM label of a SubjectPublicKeyInfo.
    pub const PEM_LABEL: &str = "PUBLIC KEY";

    fn new(algorithm: Algorithm, bytes: &[u8]) -> Result<Self> {
        match algorithm {
            Algorithm::MlDsa87 => {
                ml_dsa_encoded_key(bytes)?;
                // Catches zeroed buffers, for which anyone can forge signatures.
                // No check can detect every deliberately weak key.
                if bytes.iter().skip(ML_DSA_RHO_LEN).all(|&byte| byte == 0) {
                    return Err(Error::Key("ML-DSA public key has t1 = 0"));
                }
            }
            Algorithm::MlKem1024 => {
                let encoded = bytes.try_into().map_err(|_| WRONG_LENGTH)?;
                EncapsulationKey1024::new(encoded)
                    .map_err(|_| Error::Key("ML-KEM public key fails the modulus check"))?;
            }
        }
        Ok(Self {
            algorithm,
            bytes: bytes.to_vec(),
        })
    }

    /// Parse a SubjectPublicKeyInfo from PEM or DER.
    pub fn parse(input: &[u8]) -> Result<Self> {
        Self::from_der(&decode_one(input, Self::PEM_LABEL)?)
    }

    /// Parse a SubjectPublicKeyInfo from DER.
    pub fn from_der(der: &[u8]) -> Result<Self> {
        let spki: SubjectPublicKeyInfoOwned = decode_canonical(der)?;
        Self::from_spki(&spki)
    }

    pub(crate) fn from_spki(spki: &SubjectPublicKeyInfoOwned) -> Result<Self> {
        let algorithm = Algorithm::from_identifier(spki.algorithm.owned_to_ref())?;
        let bytes = spki.subject_public_key.as_bytes().ok_or(WRONG_LENGTH)?;
        Self::new(algorithm, bytes)
    }

    pub(crate) fn to_spki(&self) -> Result<SubjectPublicKeyInfoOwned> {
        let spki = SubjectPublicKeyInfoRef {
            algorithm: self.algorithm.identifier(),
            subject_public_key: BitStringRef::from_bytes(&self.bytes)?,
        };
        Ok(spki.ref_to_owned())
    }

    /// Encode as a DER SubjectPublicKeyInfo.
    pub fn to_der(&self) -> Result<Vec<u8>> {
        Ok(self.to_spki()?.to_der()?)
    }

    /// Encode as a PEM SubjectPublicKeyInfo.
    pub fn to_pem(&self) -> Result<String> {
        encode_pem(Self::PEM_LABEL, &self.to_der()?)
    }

    /// The key's algorithm.
    pub fn algorithm(&self) -> Algorithm {
        self.algorithm
    }

    /// The leftmost 160 bits of the SHA-384 hash of the key (RFC 7093, method 2).
    pub fn key_id(&self) -> Vec<u8> {
        Sha384::digest(&self.bytes).into_iter().take(20).collect()
    }

    pub(crate) fn verify(&self, message: &[u8], signature: &[u8]) -> Result<()> {
        if self.algorithm != Algorithm::MlDsa87 {
            return Err(NOT_A_SIGNING_KEY);
        }
        let signature = Signature::try_from(signature).map_err(|_| Error::BadSignature)?;
        VerifyingKey::<MlDsa87>::decode(ml_dsa_encoded_key(&self.bytes)?)
            .verify_with_context(message, CONTEXT, &signature)
            .then_some(())
            .ok_or(Error::BadSignature)
    }
}

const WRONG_LENGTH: Error = Error::Key("wrong length");
const NOT_A_SIGNING_KEY: Error = Error::Key("ML-KEM keys cannot sign or verify");

fn ml_dsa_encoded_key(bytes: &[u8]) -> Result<&EncodedVerifyingKey<MlDsa87>> {
    bytes.try_into().map_err(|_| WRONG_LENGTH)
}

/// Tag of the `seed` alternative of the private key CHOICE, which RFC 9881 and
/// RFC 9935 (section 6 of each) define the same way.
const SEED_TAG: Tag = Tag::ContextSpecific {
    constructed: false,
    number: TagNumber(0),
};

/// The `both` alternative of the private key CHOICE.
#[derive(Sequence)]
struct SeedAndExpandedKey<'a> {
    seed: &'a OctetStringRef,
    expanded_key: &'a OctetStringRef,
}

/// A private key, held as its seed.
pub struct PrivateKey {
    seed: Zeroizing<Vec<u8>>,
    public_key: PublicKey,
}

impl PrivateKey {
    /// PEM label of an unencrypted PKCS #8 private key.
    pub const PEM_LABEL: &str = "PRIVATE KEY";

    /// Generate a key from the operating system's random number generator.
    pub fn generate(algorithm: Algorithm) -> Result<Self> {
        let mut seed = Zeroizing::new(vec![0; algorithm.seed_len()]);
        getrandom::fill(&mut seed)?;
        Self::from_seed(algorithm, &seed)
    }

    fn from_seed(algorithm: Algorithm, seed: &[u8]) -> Result<Self> {
        let bytes = match algorithm {
            Algorithm::MlDsa87 => ml_dsa_key(seed)?.verifying_key().encode().to_vec(),
            Algorithm::MlKem1024 => ml_kem_key(seed)?.encapsulation_key().to_bytes().to_vec(),
        };
        Ok(Self {
            seed: Zeroizing::new(seed.to_vec()),
            public_key: PublicKey { algorithm, bytes },
        })
    }

    /// Parse a PKCS #8 private key from PEM or DER.
    pub fn parse(input: &[u8]) -> Result<Self> {
        Self::from_der(&decode_one(input, Self::PEM_LABEL)?)
    }

    /// Parse a PKCS #8 private key in the `seed` or `both` format. Any
    /// redundant expanded or public key must match the seed.
    pub fn from_der(der: &[u8]) -> Result<Self> {
        let info = PrivateKeyInfoRef::from_der(der)?;
        let algorithm = Algorithm::from_identifier(info.algorithm)?;
        let choice = AnyRef::from_der(info.private_key.as_bytes())?;
        let key = match choice.tag() {
            SEED_TAG => Self::from_seed(algorithm, choice.value())?,
            Tag::Sequence => {
                let both: SeedAndExpandedKey<'_> = choice.decode_as()?;
                let key = Self::from_seed(algorithm, both.seed.as_bytes())?;
                let expected = key.expanded_key()?;
                if !bool::from(expected.ct_eq(both.expanded_key.as_bytes())) {
                    return Err(Error::Key("expanded key does not match the seed"));
                }
                key
            }
            _ => return Err(Error::Key("keys without a seed are not supported")),
        };
        match info.public_key {
            Some(bits) if bits.as_bytes() != Some(&key.public_key.bytes) => {
                Err(Error::Key("public key does not match the seed"))
            }
            _ => Ok(key),
        }
    }

    /// Encode as PKCS #8 DER in the `seed` format.
    pub fn to_der(&self) -> Result<Zeroizing<Vec<u8>>> {
        let choice = Zeroizing::new(AnyRef::new(SEED_TAG, &self.seed)?.to_der()?);
        let algorithm = self.public_key.algorithm.identifier();
        let info = PrivateKeyInfoRef::new(algorithm, OctetStringRef::new(&choice)?);
        Ok(Zeroizing::new(info.to_der()?))
    }

    /// Encode as PKCS #8 PEM in the `seed` format.
    pub fn to_pem(&self) -> Result<Zeroizing<String>> {
        encode_pem(Self::PEM_LABEL, &self.to_der()?).map(Zeroizing::new)
    }

    /// The matching public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public_key
    }

    /// The FIPS 203/204 expanded encoding. The crates deprecate it as a storage
    /// format; we only use it to check keys written by others.
    #[allow(deprecated)]
    fn expanded_key(&self) -> Result<Zeroizing<Vec<u8>>> {
        use ml_kem::ExpandedKeyEncoding as _;
        Ok(Zeroizing::new(match self.public_key.algorithm {
            Algorithm::MlDsa87 => Zeroizing::new(ml_dsa_key(&self.seed)?.to_expanded()).to_vec(),
            Algorithm::MlKem1024 => {
                Zeroizing::new(ml_kem_key(&self.seed)?.to_expanded_bytes()).to_vec()
            }
        }))
    }

    /// Hedged ML-DSA signing. The signature is verified before it is released
    /// so that a fault during signing cannot leak the key.
    pub(crate) fn sign(&self, message: &[u8], rng: &mut impl TryCryptoRng) -> Result<Vec<u8>> {
        if self.public_key.algorithm != Algorithm::MlDsa87 {
            return Err(NOT_A_SIGNING_KEY);
        }
        let signature = ml_dsa_key(&self.seed)?
            .sign_randomized(message, CONTEXT, rng)
            .map_err(|_| Error::Signing)?
            .encode()
            .to_vec();
        self.public_key
            .verify(message, &signature)
            .map_err(|_| Error::Signing)?;
        Ok(signature)
    }
}

impl fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrivateKey")
            .field("algorithm", &self.public_key.algorithm)
            .finish_non_exhaustive()
    }
}

fn ml_dsa_key(seed: &[u8]) -> Result<ExpandedSigningKey<MlDsa87>> {
    let seed = seed.try_into().map_err(|_| WRONG_LENGTH)?;
    Ok(ExpandedSigningKey::from_seed(seed))
}

fn ml_kem_key(seed: &[u8]) -> Result<DecapsulationKey1024> {
    let seed = seed.try_into().map_err(|_| WRONG_LENGTH)?;
    Ok(DecapsulationKey1024::from_seed(seed))
}
