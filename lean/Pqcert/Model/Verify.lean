import Pqcert.Model.Profile

/-!
# Path validation

Model of `src/verify.rs`.
-/

namespace Pqcert

def MAX_CHAIN_LEN : Nat := 8

/-- Models `check_validity`. -/
def checkValidity (cert : Certificate) (now : Nat) : Result Unit :=
  require (cert.inner.notBefore ≤ now && now ≤ cert.inner.notAfter)
    (.validity cert.inner.notBefore cert.inner.notAfter)

/-- The `purposes` expression in `check_may_certify`. -/
def effectivePurposes (target : Certificate) : List Oid :=
  let signs (usage : Decoded (List KeyUsageBit)) :=
    usage.value.contains .digitalSignature || usage.value.contains .nonRepudiation
  match target.extensions.purposes with
  | some purposes => purposes
  | none => if target.extensions.keyUsage.any signs then [.anyExtendedKeyUsage] else []

/-- Models `check_may_certify`. -/
def checkMayCertify (ca target : Certificate) : Result Unit := do
  require ca.extensions.isCa (.path "issuer is not a CA")
  ifSome ca.extensions.purposes fun allowed =>
    require
      (allowed.contains .anyExtendedKeyUsage || (effectivePurposes target).all allowed.contains)
      (.path "purpose is not allowed by an issuing CA")

/-- Models `authority_cert_matches`. -/
def authorityCertMatches (cert issuer : Certificate) : Bool :=
  match cert.extensions.authorityKeyId with
  | none => true
  | some aki =>
    aki.value.certSerial.all (· == issuer.inner.serial) &&
      aki.value.certIssuer.all (·.contains (.directoryName issuer.inner.issuer))

/-- The `key_ids_match` expression in `check_issued_by`. -/
def keyIdsMatch (cert issuer : Certificate) : Bool :=
  match cert.extensions.authorityKeyIdBytes, issuer.extensions.subjectKeyIdBytes with
  | some authority, some subject => authority == subject
  | _, _ => cert.inner == issuer.inner || cert.hasMtcProof

/-- The two updates of `max_path_len` in the loop of `verify_path`. `u8::saturating_sub`
is subtraction on `Nat`. -/
def updatePathLen (maxPathLen : Option Nat) (cert : Certificate) : Result (Option Nat) := do
  let maxPathLen ←
    if cert.inner.issuer != cert.inner.subject then
      match maxPathLen with
      | some 0 => throw (.path "pathLenConstraint exceeded")
      | other => pure (other.map (· - 1))
    else
      pure maxPathLen
  match maxPathLen, cert.extensions.pathLen with
  | some a, some b => pure (some (min a b))
  | a, b => pure (a.or b)

variable (P : Primitives) (subtrees : List TrustedSubtree)

/-- Models `verify_proof`. -/
def verifyProof (cert ca : Certificate) : Result Unit := do
  require cert.hasMtcProof (.mtc "a Merkle Tree CA must not sign certificates directly")
  P.verifyProof cert.inner ca.inner subtrees

/-- Models `check_issued_by`. -/
def checkIssuedBy (cert issuer : Certificate) : Result Unit := do
  require (cert.inner.issuer == issuer.inner.subject) (.path "issuer name does not match")
  require (keyIdsMatch cert issuer) (.path "key identifiers do not match")
  require (authorityCertMatches cert issuer) (.path "authority issuer and serial do not match")
  if issuer.extensions.mtcCa.isSome then verifyProof P subtrees cert issuer
  else
    verifyEnvelope P cert.inner.tbsDer cert.inner.signatureAlgorithm cert.inner.signatureValue
      issuer.publicKey

/-- The loop in `verify_path` and the two checks after it. The list runs from the
anchor down. -/
def verifyBelow (target : Certificate) (now : Nat) (issuer : Certificate)
    (maxPathLen : Option Nat) : List Certificate → Result Unit
  | [] => do
    checkIssuedBy P subtrees target issuer
    checkValidity target now
  | cert :: rest => do
    checkIssuedBy P subtrees cert issuer
    checkValidity cert now
    checkMayCertify cert target
    let maxPathLen ← updatePathLen maxPathLen cert
    verifyBelow target now cert maxPathLen rest

/-- The `if anchor.extensions().mtc_ca.is_none()` in `verify_path`. -/
def checkAnchor (anchor : Certificate) : Result Unit :=
  if anchor.extensions.mtcCa.isNone then do
    require (anchor.inner.issuer == anchor.inner.subject) (.path "trust anchor is not self-signed")
    checkIssuedBy P subtrees anchor anchor
  else
    pure ()

/-- Models `verify_path`. -/
def verifyPath (path : List Certificate) (anchor : Certificate) (now : Nat) : Result Unit := do
  checkAnchor P subtrees anchor
  checkValidity anchor now
  match path with
  | [] => pure ()
  | target :: intermediates =>
    checkMayCertify anchor target
    verifyBelow P subtrees target now anchor anchor.extensions.pathLen intermediates.reverse

/-- The loop in `verify_chain`. `error` is the result if no remaining anchor matches. -/
def tryAnchors (chain : List Certificate) (last : Certificate) (now : Nat) (error : Error) :
    List Certificate → Result Certificate
  | [] => .error error
  | anchor :: rest =>
    if anchor.inner.subject == last.inner.issuer ||
        (last.extensions.mtcCa.isSome && anchor.inner == last.inner) then
      let path := if anchor.inner == last.inner then chain.dropLast else chain
      match verifyPath P subtrees path anchor now with
      | .ok () => .ok anchor
      | .error error => tryAnchors chain last now error rest
    else
      tryAnchors chain last now error rest

/-- Models `verify_chain_with_subtrees`. -/
def verifyChainWithSubtrees (chain anchors : List Certificate) (now : Nat) :
    Result Certificate := do
  let last ← okOr chain.getLast? (.path "chain is empty")
  require (chain.length ≤ MAX_CHAIN_LEN) (.path "chain is too long")
  require (allDistinct (chain.map (·.inner))) (.path "certificate appears more than once")
  tryAnchors P subtrees chain last now (.path "no trust anchor matches the issuer") anchors

/-- Models `verify_chain`. -/
def verifyChain (chain anchors : List Certificate) (now : Nat) : Result Certificate :=
  verifyChainWithSubtrees P [] chain anchors now

end Pqcert
