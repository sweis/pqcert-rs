import Std.Data.HashMap
import Conformance.Parse

/-!
# Conformance runner

Replays the cases from `examples/gen_lean_cases.rs` through the model and compares each
result with what the Rust library returned. Input is one case per line: an operation, its
arguments, and the expected result, separated by tabs. The last line is `end <count>`.
-/

namespace Conformance

open Pqcert

/-! ## Rendering -/

def showHex (b : Bytes) : String :=
  if b.isEmpty then "-"
  else String.ofList (b.flatMap fun x => [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar])

def showOid (oid : Oid) : String := ".".intercalate (oid.map toString)

def showOpt {α : Type} (f : α → String) (x : Option α) : String := (x.map f).getD "."

def showList {α : Type} (f : α → String) (l : List α) : String :=
  if l.isEmpty then "." else ",".intercalate (l.map f)

def showError (e : Error) : String :=
  let text := match e with
    | .der => "Der"
    | .encoding => "Encoding"
    | .unsupportedAlgorithm oid => s!"UnsupportedAlgorithm:{showOid oid}"
    | .key reason => s!"Key:{reason}"
    | .name => "Name"
    | .profile rule => s!"Profile:{rule}"
    | .unsupportedExtension oid => s!"UnsupportedExtension:{showOid oid}"
    | .badSignature => "BadSignature"
    | .path reason => s!"Path:{reason}"
    | .validity notBefore notAfter => s!"Validity:{notBefore}:{notAfter}"
    | .lifetime => "Lifetime"
    | .pathLen => "PathLen"
    | .mtc reason => s!"Mtc:{reason}"
    | .signing => "Signing"
  "err:" ++ (text.replace " " "_").replace "," "+"

def showResult {α : Type} (f : α → String) : Result α → String
  | .ok a => "ok:" ++ f a
  | .error e => showError e

def showAlgorithm : Algorithm → String
  | .mlDsa87 => "ml-dsa-87"
  | .mlKem1024 => "ml-kem-1024"

/-- What the accessors of `Certificate` and `Extensions` return. -/
def showCertificate (c : Certificate) : String :=
  let e := c.extensions
  ":".intercalate [showAlgorithm c.publicKey.algorithm, toString e.isCa, showOpt toString e.pathLen,
    showOpt (showList showOid) e.purposes, showOpt showHex e.subjectKeyIdBytes,
    showOpt showHex e.authorityKeyIdBytes, showList (showOid ·.oid) e.other,
    toString c.hasMtcProof, toString c.isCnsa2]

def showAltName : AltName → String
  | .dns text => "d" ++ showHex text
  | .ip octets => "i" ++ showHex octets
  | .email text => "e" ++ showHex text
  | .uri text => "u" ++ showHex text

def showRequest (r : Request) : String :=
  ":".intercalate [showAlgorithm r.publicKey.algorithm, showList showHex r.subject.name,
    showList showAltName r.subject.altNames]

/-! ## Primitives -/

/-- The answers that only certificate creation needs. -/
structure Creation where
  keyId : Bytes := []
  similar : Bool := false
  decodeOwn : Result Unit := .ok ()
  tbsDer : Bytes := []
  signature : Bytes := []

def unanswered : Result Unit := .error (.key "the case has no answer for this call")

def primitives (f : Facts) (c : Creation := {}) : Primitives where
  verify key message signature := f.signatures.contains (key, message, signature)
  sign _ _ := some c.signature
  checkKey algorithm bytes := (f.keys.lookup (algorithm, bytes)).getD unanswered
  keyId _ := c.keyId
  checkName name := (f.names.lookup name).getD unanswered
  namesAreSimilar a b := a == b || c.similar
  namesAreSimilar_refl _ := by simp
  isDnsName := f.dnsNames.contains
  isEmail := f.emails.contains
  isUri := f.uris.contains
  isCanonicalOid := f.oids.contains
  checkTrustAnchorName name := (f.anchorNames.lookup name).getD unanswered
  decodeProof serial bytes := (f.decodedProofs.lookup (serial.octets, bytes)).getD unanswered
  verifyProof cert ca subtrees :=
    if subtrees != f.subtrees then unanswered
    else (f.proofs.lookup (cert.tbsDer, cert.signatureValue.bytes, ca.tbsDer)).getD unanswered
  encodeTbs _ := c.tbsDer
  decodeOwn _ := c.decodeOwn

/-! ## Cases -/

def serialRandomness : Bytes → Option SerialRandomness
  | first :: rest => if h : rest.length = 19 then some ⟨first, rest, h⟩ else none
  | [] => none

/-- Runs `self_sign` or `issue`. The random values come from the certificate that Rust
returned. If it returned an error, any signature that verifies will do. -/
def create (signer : PublicKey) (c : Creation) (expected : String)
    (run : Primitives → PrivateKey → SerialRandomness → Result Certificate) : Parser String := do
  let signer : PrivateKey := ⟨[], signer⟩
  if expected.startsWith "ok:" then
    let cert ← x509 (expected.drop 3).toString
    let some random := serialRandomness cert.serial.octets | return "serial is not 20 octets"
    let c := { c with tbsDer := cert.tbsDer, signature := cert.signatureValue.bytes }
    let same (actual : Certificate) :=
      if actual.inner == cert then (expected.drop 3).toString else "a different certificate"
    return showResult same (run (primitives (← get) c) signer random)
  let c := { c with signature := padded SIGNATURE_LEN (List.replicate digestLen 0) }
  modify fun f => { f with signatures := [(signer.publicKey.bytes, c.tbsDer, c.signature)] }
  return showResult (fun _ => "a certificate")
    (run (primitives (← get) c) signer ⟨0, List.replicate 19 0, rfl⟩)

/-- Returns the model's result. -/
def runCase (expected : String) : List String → Parser String
  | ["profile", cert] => do
    let cert ← x509 cert
    return showResult showCertificate (Certificate.fromX509 (primitives (← get)) cert)
  | ["verify", now, chain, anchors, subtrees] => do
    let subtrees ← list "," hex subtrees
    modify fun f => { f with subtrees }
    let (now, chain, anchors) := (← nat now, ← list " " x509 chain, ← list " " x509 anchors)
    let P := primitives (← get)
    return showResult (fun anchor => toString (anchors.idxOf anchor.inner)) do
      let chain ← collect (Certificate.fromX509 P) chain
      let trusted ← collect (Certificate.fromX509 P) anchors
      if subtrees.isEmpty then verifyChain P chain trusted now
      else verifyChainWithSubtrees P subtrees chain trusted now
  | ["self_sign", key, keyId, t, decodeOwn] => do
    let t ← template t
    create (← publicKey key) { keyId := ← hex keyId, decodeOwn := ← answer decodeOwn } expected
      fun P signer random => selfSign P signer t random
  | ["issue", signer, issuer, key, keyId, t, similar, decodeOwn] => do
    let (issuer, key, t) := (← x509 issuer, ← publicKey key, ← template t)
    let c := { keyId := ← hex keyId, similar := ← bool similar, decodeOwn := ← answer decodeOwn }
    create (← publicKey signer) c expected fun P signer random => do
      issue P signer (← Certificate.fromX509 P issuer) key t random
  | ["request", req] => do
    let req ← certReq req
    return showResult showRequest (Request.fromCertReq (primitives (← get)) req)
  | _ => failure

structure Totals where
  /-- Cases per operation and outcome, where an outcome is `ok` or an error without its numbers. -/
  outcomes : Std.HashMap (String × String) Nat := {}
  cases : Nat := 0
  failures : Nat := 0
  announced : Option Nat := none

def outcome (expected : String) : String :=
  match expected.splitOn ":" with
  | ["err", kind, text] => if kind.startsWith "Unsupported" then kind else s!"{kind}:{text}"
  | "err" :: kind :: _ => kind
  | _ => "ok"

def maxReported : Nat := 10

partial def loop (stdin : IO.FS.Stream) (t : Totals) : IO Totals := do
  let line ← stdin.getLine
  if line.isEmpty then return t
  let fields := line.trimAsciiEnd.toString.splitOn "\t"
  if let ["end", count] := fields then return { t with announced := count.toNat? }
  let expected := fields.getLastD ""
  let key := (fields.headD "", outcome expected)
  let t := { t with cases := t.cases + 1, outcomes := t.outcomes.alter key (some <| ·.getD 0 + 1) }
  let actual := ((runCase expected fields.dropLast).run' {}).getD "unreadable case"
  if actual == expected then return ← loop stdin t
  if t.failures < maxReported then
    IO.eprintln s!"MISMATCH in case {t.cases}\n{line}  rust: {expected}\n  lean: {actual}"
  loop stdin { t with failures := t.failures + 1 }

end Conformance

open Conformance in
def main : IO UInt32 := do
  let t ← loop (← IO.getStdin) {}
  let rows := t.outcomes.toList.mergeSort fun a b => a.1.1 ++ a.1.2 ≤ b.1.1 ++ b.1.2
  for ((op, outcome), n) in rows do
    IO.println s!"{op}\t{n}\t{outcome}"
  if t.announced != some t.cases || t.cases == 0 then
    IO.eprintln s!"the input ended early, after {t.cases} cases"
    return 1
  if t.failures != 0 then
    IO.eprintln s!"{t.failures} of {t.cases} cases disagree"
    return 1
  IO.println s!"{t.cases} cases: the Lean model agrees with the Rust library on all of them"
  return 0
