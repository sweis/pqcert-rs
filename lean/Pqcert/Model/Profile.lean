import Pqcert.Model.Extensions

/-!
# Profile checks

Model of `src/profile.rs` and `Certificate::from_der`.
-/

namespace Pqcert

def UNSUPPORTED_CONSTRAINTS : List Oid :=
  [.nameConstraints, .policyConstraints, .policyMappings, .inhibitAnyPolicy, .ipAddrBlocks,
    .autonomousSysIds, .ipAddrBlocksV2, .autonomousSysIdsV2, .proxyCertInfo]

def SIGNING_PURPOSES : List Oid := [.clientAuth, .codeSigning, .timeStamping, .ocspSigning]

/-- Models `Authentication`. The decoded proof is not kept. -/
inductive Authentication where
  | signature | mtcProof | unsigned
  deriving DecidableEq

/-- Models `MtcCa::check`. -/
def MtcCa.check (value : MtcCa) : Result Unit := do
  Algorithm.requireSignature value.signatureAlgorithm
  ensure (value.minSerial ≥ 2 ^ 48 && value.maxSerial ≥ 2 ^ 48)
    "Merkle Tree CA serial bounds must be at least 2^48"

/-- Models `is_critical`. -/
def isCritical {α : Type} (extension : Option (Decoded α)) : Bool := extension.any (·.critical)

/-- Models `if let Some(value) = x { f(value)? }`. -/
def ifSome {α : Type} (x : Option α) (f : α → Result Unit) : Result Unit :=
  match x with
  | some a => f a
  | none => pure ()

/-- Models `check_key_usage`. -/
def checkKeyUsage (extensions : Extensions) (required optional : List KeyUsageBit) :
    Result Unit := do
  let keyUsage ← okOr extensions.keyUsage (.profile "keyUsage must be present")
  ensure keyUsage.critical "keyUsage must be critical"
  ensure (required.all keyUsage.value.contains) "keyUsage lacks a required bit"
  ensure (keyUsage.value.all (required ++ optional).contains) "keyUsage has a forbidden bit"

/-- Models `require_authority_key_id`. -/
def requireAuthorityKeyId (extensions : Extensions) (authentication : Authentication) :
    Result Unit :=
  ensure (extensions.authorityKeyId.isSome || authentication == .mtcProof)
    "authorityKeyIdentifier must be present"

/-- Models `claims_self_signed`. -/
def claimsSelfSigned (cert : X509) (extensions : Extensions) : Bool :=
  let authority := extensions.authorityKeyIdBytes
  cert.issuer == cert.subject && (authority.isNone || authority == extensions.subjectKeyIdBytes)

variable (P : Primitives)

/-- The `check_identifiers` closure in `check_signature_fields`. -/
def checkIdentifiers (cert : X509) : Result Unit :=
  ensure (cert.signatureAlgorithm.parameters.isNone && cert.signatureAlgorithm == cert.signature)
    "signature algorithms must match and have no parameters"

/-- Models `check_signature_fields`. -/
def checkSignatureFields (cert : X509) (extensions : Extensions) : Result Authentication :=
  match extensions.mtcCa with
  | some mtcCa =>
    if cert.signatureAlgorithm.oid == .unsigned then do
      checkIdentifiers cert
      ensure (cert.signatureValue.asBytes == some []) "signature must be empty"
      ensure (mtcCa.critical && extensions.isCa)
        "the Merkle Tree CA extension must be critical and in a CA certificate"
      mtcCa.value.check
      P.checkTrustAnchorName cert.subject
      pure .unsigned
    else
      throw (.mtc "a Merkle Tree CA certificate must be unsigned")
  | none =>
    if cert.signatureAlgorithm.oid == .mtcProof then do
      checkIdentifiers cert
      P.checkTrustAnchorName cert.issuer
      ensure (cert.issuer != cert.subject) "a Merkle Tree Certificate must not be self-issued"
      let signature ←
        okOr cert.signatureValue.asBytes (.mtc "proof is not a whole number of bytes")
      P.decodeProof cert.serial signature
      pure .mtcProof
    else do
      Algorithm.requireSignature cert.signatureAlgorithm
      Algorithm.requireSignature cert.signature
      ensure (cert.signatureValue.asBytes.map (·.length) == some SIGNATURE_LEN)
        "signature has the wrong length"
      pure .signature

/-- The check on the issuer name in `check_base_fields`. -/
def checkIssuerName (cert : X509) (authentication : Authentication) : Result Unit :=
  if authentication != .unsigned || cert.issuer != unsignedIssuer then P.checkName cert.issuer
  else pure ()

/-- Models `check_base_fields`. -/
def checkBaseFields (cert : X509) (authentication : Authentication) : Result Unit := do
  let serial := cert.serial.octets
  ensure (serial.head?.any (· < 0x80) && serial != [0]) "serial number must be positive"
  ensure (serial.length ≤ 20) "serial number is longer than 20 octets"
  ensure (cert.notBefore ≤ cert.notAfter) "notBefore is after notAfter"
  ensure (!cert.issuer.isEmpty) "issuer must not be empty"
  checkIssuerName P cert authentication
  P.checkName cert.subject
  ensure (cert.issuerUniqueId.isNone && cert.subjectUniqueId.isNone)
    "unique identifiers must not be present"

/-- The closure in `check_alt_names`. -/
def checkAltName : GeneralName → Result Unit
  | .directoryName name => do
    ensure (!name.isEmpty) "empty directoryName in subjectAltName"
    P.checkName name
  | .registeredId oid =>
    ensure (P.isCanonicalOid oid) "object identifier is not canonical or too large"
  | name => do
    let _ ← AltName.fromGeneralName P name
    pure ()

/-- Models `check_alt_names`. -/
def checkAltNames (names : List GeneralName) : Result Unit := do
  ensure (!names.isEmpty) "subjectAltName must not be empty"
  tryForEach (checkAltName P) names

/-- The `match aki.authority_cert_issuer` in `check_common_extensions`. -/
def checkAuthorityCertIssuer (names : List GeneralName) : Result Unit :=
  let error := Error.profile "authorityCertIssuer must be one non-empty directoryName"
  match names with
  | [.directoryName name] =>
    if name == unsignedIssuer then pure ()
    else if !name.isEmpty then P.checkName name
    else throw error
  | _ => throw error

/-- Models `check_common_extensions`. -/
def checkCommonExtensions (cert : X509) (extensions : Extensions) : Result Unit := do
  tryForEach
    (fun ext => require (!(ext.critical || UNSUPPORTED_CONSTRAINTS.contains ext.oid))
      (.unsupportedExtension ext.oid))
    extensions.other
  ensure (!isCritical extensions.subjectKeyId && !isCritical extensions.authorityKeyId)
    "key identifiers must not be critical"
  ifSome extensions.authorityKeyId fun aki => do
    ensure aki.value.keyIdentifier.isSome "authorityKeyIdentifier must have a keyIdentifier"
    ensure (aki.value.certIssuer.isSome == aki.value.certSerial.isSome)
      "authorityCertIssuer and authorityCertSerialNumber must appear together"
    ifSome aki.value.certIssuer (checkAuthorityCertIssuer P)
  ensure (extensions.purposes.all (!·.isEmpty)) "extendedKeyUsage must not be empty"
  ifSome extensions.policies fun policies => do
    ensure (!policies.critical) "certificatePolicies must not be critical"
    ensure (!policies.value.isEmpty) "certificatePolicies must not be empty"
    ensure (allDistinct policies.value) "duplicate certificate policy"
  ensure (!cert.subject.isEmpty || isCritical extensions.subjectAltName)
    "an empty subject requires a critical subjectAltName"
  ifSome extensions.subjectAltName fun altNames => checkAltNames P altNames.value

/-- Models `check_ca`. -/
def checkCa (cert : X509) (algorithm : Algorithm) (extensions : Extensions)
    (authentication : Authentication) : Result Unit := do
  ensure (algorithm == .mlDsa87) "a CA key must be ML-DSA-87"
  ensure (!cert.subject.isEmpty) "a CA subject must not be empty"
  ensure (isCritical extensions.basicConstraints)
    "basicConstraints must be critical in a CA certificate"
  if authentication == .unsigned then
    checkKeyUsage extensions [.keyCertSign] [.cRLSign, .digitalSignature, .nonRepudiation]
  else
    ensure extensions.subjectKeyId.isSome "a CA certificate must have a subjectKeyIdentifier"
    checkKeyUsage extensions [.keyCertSign, .cRLSign] [.digitalSignature, .nonRepudiation]
    if claimsSelfSigned cert extensions then
      ensure extensions.pathLen.isNone
        "a self-signed CA certificate must not have a pathLenConstraint"
    else
      requireAuthorityKeyId extensions authentication

/-- Models `check_end_entity`. -/
def checkEndEntity (algorithm : Algorithm) (extensions : Extensions)
    (authentication : Authentication) : Result Unit := do
  ensure extensions.pathLen.isNone "pathLenConstraint is only allowed in CA certificates"
  requireAuthorityKeyId extensions authentication
  let (required, optional) : KeyUsageBit × List KeyUsageBit :=
    match algorithm with
    | .mlDsa87 => (.digitalSignature, [.nonRepudiation])
    | .mlKem1024 => (.keyEncipherment, [])
  checkKeyUsage extensions [required] optional
  let purposes ← okOr extensions.purposes
    (.profile "an end-entity certificate must have extendedKeyUsage")
  ensure (!purposes.contains .anyExtendedKeyUsage) "anyExtendedKeyUsage must not be asserted"
  ensure (algorithm == .mlDsa87 || !purposes.any SIGNING_PURPOSES.contains)
    "extendedKeyUsage is inconsistent with keyEncipherment"

/-- The `if extensions.is_ca()` in `profile::check`. -/
def checkRole (cert : X509) (algorithm : Algorithm) (extensions : Extensions)
    (authentication : Authentication) : Result Unit :=
  if extensions.isCa then checkCa cert algorithm extensions authentication
  else checkEndEntity algorithm extensions authentication

/-- Models `profile::check`. Returns whether there is a Merkle tree proof. -/
def checkProfile (cert : X509) (algorithm : Algorithm) (extensions : Extensions) :
    Result Bool := do
  ensure (cert.version == 2) "version must be 3"
  let authentication ← checkSignatureFields P cert extensions
  checkBaseFields P cert authentication
  checkCommonExtensions P cert extensions
  checkRole cert algorithm extensions authentication
  pure (authentication == .mtcProof)

/-- Models `Certificate`. -/
structure Certificate where
  inner : X509
  publicKey : PublicKey
  extensions : Extensions
  /-- Models `mtc_proof.is_some()`. -/
  hasMtcProof : Bool

/-- Models `Certificate::is_cnsa2`. -/
def Certificate.isCnsa2 (cert : Certificate) : Bool :=
  !cert.hasMtcProof && cert.extensions.mtcCa.isNone

/-- Models `Certificate::from_der` after the outer `decode_canonical`. -/
def Certificate.fromX509 (inner : X509) : Result Certificate := do
  let publicKey ← PublicKey.fromSpki P inner.publicKey
  let extensions ← Extensions.decode inner.extensions
  let hasMtcProof ← checkProfile P inner publicKey.algorithm extensions
  pure ⟨inner, publicKey, extensions, hasMtcProof⟩

/-- The invariant of the Rust type: `from_der` is its only constructor. -/
def Certificate.Parsed (cert : Certificate) : Prop :=
  Certificate.fromX509 P cert.inner = .ok cert

end Pqcert
