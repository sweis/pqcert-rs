import Pqcert.Types

/-!
# Keys and signed envelopes

Model of `src/key.rs` and of the envelope functions in `src/encoding.rs`.
-/

namespace Pqcert

def SIGNATURE_LEN : Nat := 4627

def NOT_A_SIGNING_KEY : Error := .key "ML-KEM keys cannot sign or verify"

/-- Models `BitString::as_bytes`. -/
def BitString.asBytes (b : BitString) : Option Bytes :=
  if b.unusedBits = 0 then some b.bytes else none

/-- Models `Algorithm::identifier`. -/
def Algorithm.identifier : Algorithm → AlgorithmIdentifier
  | .mlDsa87 => ⟨.mlDsa87, none⟩
  | .mlKem1024 => ⟨.mlKem1024, none⟩

/-- Models `Algorithm::from_identifier`. -/
def Algorithm.fromIdentifier (id : AlgorithmIdentifier) : Result Algorithm := do
  let found := [Algorithm.mlDsa87, .mlKem1024].find? fun a => a.identifier.oid == id.oid
  let algorithm ← okOr found (.unsupportedAlgorithm id.oid)
  ensure id.parameters.isNone "algorithm parameters must be absent"
  pure algorithm

/-- Models `Algorithm::require_signature`. -/
def Algorithm.requireSignature (id : AlgorithmIdentifier) : Result Unit := do
  let algorithm ← Algorithm.fromIdentifier id
  ensure (algorithm == .mlDsa87) "signature algorithm must be ML-DSA-87"

/-- Models `PublicKey::to_spki`. -/
def PublicKey.toSpki (key : PublicKey) : SubjectPublicKeyInfo :=
  ⟨key.algorithm.identifier, ⟨0, key.bytes⟩⟩

variable (P : Primitives)

/-- Models `PublicKey::from_spki`. -/
def PublicKey.fromSpki (spki : SubjectPublicKeyInfo) : Result PublicKey := do
  let algorithm ← Algorithm.fromIdentifier spki.algorithm
  let bytes ← okOr spki.key.asBytes (.key "wrong length")
  P.checkKey algorithm bytes
  pure ⟨algorithm, bytes⟩

/-- Models `PublicKey::verify`. -/
def PublicKey.verify (key : PublicKey) (message signature : Bytes) : Result Unit := do
  require (key.algorithm == .mlDsa87) NOT_A_SIGNING_KEY
  require (P.verify key.bytes message signature) .badSignature

/-- Models `PrivateKey::sign`, which verifies the signature before releasing it. -/
def PrivateKey.sign (key : PrivateKey) (message : Bytes) : Result Bytes := do
  require (key.publicKey.algorithm == .mlDsa87) NOT_A_SIGNING_KEY
  let signature ← okOr (P.sign key.seed message) .signing
  require (key.publicKey.verify P message signature).toBool .signing
  pure signature

/-- Models `verify_envelope` on an envelope that has already been decoded. -/
def verifyEnvelope (toBeSigned : Bytes) (algorithm : AlgorithmIdentifier) (signature : BitString)
    (key : PublicKey) : Result Unit := do
  Algorithm.requireSignature algorithm
  let signature ← okOr signature.asBytes .badSignature
  key.verify P toBeSigned signature

end Pqcert
