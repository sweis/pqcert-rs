import Pqcert.Model.Issue
import Pqcert.Model.Request

/-!
# Case format

Parsers for the values that `examples/gen_lean_cases.rs` writes. Each value carries the
answers of the primitives that apply to it, and parsing collects them as `Facts`.

Bytes are hex, with `-` for none. `.` is an absent value or an empty list. Keys, signed
messages and signatures are replaced by digests.
-/

namespace Conformance

open Pqcert

/-- Answers from the Rust side for the primitives. -/
structure Facts where
  keys : List ((Algorithm × Bytes) × Result Unit) := []
  names : List (Name × Result Unit) := []
  anchorNames : List (Name × Result Unit) := []
  oids : List Bytes := []
  /-- By serial number and signature value. -/
  decodedProofs : List ((Bytes × Bytes) × Result Unit) := []
  /-- By message, signature value and the CA's message. -/
  proofs : List ((Bytes × Bytes × Bytes) × Result Unit) := []
  /-- The set that the answers in `proofs` hold for. -/
  subtrees : List TrustedSubtree := []
  dnsNames : List Bytes := []
  emails : List Bytes := []
  uris : List Bytes := []
  /-- `(key, message, signature)` triples that verify. -/
  signatures : List (Bytes × Bytes × Bytes) := []

abbrev Parser := StateT Facts Option

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def hexChars : List Char → Option Bytes
  | [] => some []
  | hi :: lo :: rest => do
    some (UInt8.ofNat (16 * (← hexValue hi) + (← hexValue lo)) :: (← hexChars rest))
  | _ => none

def hex (s : String) : Parser Bytes := if s == "-" then pure [] else hexChars s.toList

def nat (s : String) : Parser Nat := s.toNat?

def bool (s : String) : Parser Bool :=
  if s == "1" then pure true else if s == "0" then pure false else failure

def oid (s : String) : Parser Oid := (s.splitOn ".").mapM nat

def opt {α : Type} (f : String → Parser α) (s : String) : Parser (Option α) :=
  if s == "." then pure none else some <$> f s

def list {α : Type} (sep : String) (f : String → Parser α) (s : String) : Parser (List α) :=
  if s == "." then pure [] else (s.splitOn sep).mapM f

/-- Splits off the first character. -/
def tagged (s : String) : Parser (Char × String) :=
  match s.toList with
  | c :: rest => pure (c, String.ofList rest)
  | [] => failure

/-- `ok`, or one of the errors that a primitive can return. Messages have `_` for
spaces and `+` for commas. -/
def answer (s : String) : Parser (Result Unit) :=
  match ((s.replace "_" " ").replace "+" ",").splitOn ":" with
  | ["ok"] => pure (.ok ())
  | ["Der"] => pure (.error .der)
  | ["Encoding"] => pure (.error .encoding)
  | ["BadSignature"] => pure (.error .badSignature)
  | ["Mtc", text] => pure (.error (.mtc text))
  | ["Key", text] => pure (.error (.key text))
  | ["Profile", text] => pure (.error (.profile text))
  | _ => failure

/-- `rdn/rdn!answer!trustAnchorAnswer` -/
def name (s : String) : Parser Name := do
  let [rdns, check, anchor] := s.splitOn "!" | failure
  let (name, check, anchor) := (← list "/" hex rdns, ← answer check, ← answer anchor)
  modify fun f =>
    { f with names := (name, check) :: f.names, anchorNames := (name, anchor) :: f.anchorNames }
  pure name

/-- `text!valid` -/
def text (record : Facts → Bytes → Facts) (s : String) : Parser Bytes := do
  let [bytes, valid] := s.splitOn "!" | failure
  let bytes ← hex bytes
  if ← bool valid then modify (record · bytes)
  pure bytes

def dnsText := text fun f b => { f with dnsNames := b :: f.dnsNames }
def emailText := text fun f b => { f with emails := b :: f.emails }
def uriText := text fun f b => { f with uris := b :: f.uris }

def generalName (s : String) : Parser GeneralName := do
  match ← tagged s with
  | ('e', s) => .rfc822Name <$> emailText s
  | ('d', s) => .dnsName <$> dnsText s
  | ('n', s) => .directoryName <$> name s
  | ('u', s) => .uri <$> uriText s
  | ('i', s) => .ipAddress <$> hex s
  | ('r', s) => .registeredId <$> text (fun f b => { f with oids := b :: f.oids }) s
  | ('o', s) => .other <$> hex s
  | _ => failure

def altName (s : String) : Parser AltName := do
  match ← tagged s with
  | ('e', s) => .email <$> emailText s
  | ('d', s) => .dns <$> dnsText s
  | ('u', s) => .uri <$> uriText s
  | ('i', s) => .ip <$> hex s
  | _ => failure

def integer (s : String) : Parser Integer := do
  let octets ← hex s
  if h : isMinimalInteger octets then pure ⟨octets, h⟩ else failure

/-- Bit numbers from RFC 5280 section 4.2.1.3. -/
def keyUsageBit (s : String) : Parser KeyUsageBit := do
  let bits : List KeyUsageBit := [.digitalSignature, .nonRepudiation, .keyEncipherment,
    .dataEncipherment, .keyAgreement, .keyCertSign, .cRLSign, .encipherOnly, .decipherOnly]
  bits[← nat s]?

/-- `oid` or `oid~parameters` -/
def algorithmId (s : String) : Parser AlgorithmIdentifier :=
  match s.splitOn "~" with
  | [id] => do pure ⟨← oid id, none⟩
  | [id, parameters] => do pure ⟨← oid id, some (← hex parameters)⟩
  | _ => failure

/-- `critical|kind|value...`. A present but empty list inside an option is `[]`. -/
def extension (s : String) : Parser Extension := do
  let critical :: value := s.splitOn "|" | failure
  let names (s : String) := if s == "[]" then pure [] else list "," generalName s
  let value : ExtensionValue ←
    match value with
    | ["bc", ca, pathLen] => do pure (.basicConstraints ⟨← bool ca, ← opt nat pathLen⟩)
    | ["ku", bits] => .keyUsage <$> list "," keyUsageBit bits
    | ["eku", oids] => .extendedKeyUsage <$> list "," oid oids
    | ["san", values] => .subjectAltName <$> list "," generalName values
    | ["ski", id] => .subjectKeyId <$> hex id
    | ["aki", id, issuer, serial] => do
      pure (.authorityKeyId ⟨← opt hex id, ← opt names issuer, ← opt integer serial⟩)
    | ["cp", oids] => .policies <$> list "," oid oids
    | ["mtc", algorithm, min, max] => do
      pure (.mtcCa ⟨← algorithmId algorithm, ← nat min, ← nat max⟩)
    | ["bad", id, error] => do
      let .error error ← answer error | failure
      pure (.malformed (← oid id) error)
    | ["other", id] => .other <$> oid id
    | _ => failure
  pure ⟨← bool critical, value⟩

/-- `unusedBits~bytes` -/
def bitString (s : String) : Parser BitString := do
  let [unused, bytes] := s.splitOn "~" | failure
  pure ⟨← nat unused, ← hex bytes⟩

def digestLen : Nat := 8

/-- Shared by all signatures of the usual length. -/
def usualPadding : Bytes := List.replicate (SIGNATURE_LEN - digestLen) 0

/-- A stand-in of the right length that starts with the digest. -/
def padded (length : Nat) (digest : Bytes) : Bytes :=
  if length == SIGNATURE_LEN then digest ++ usualPadding
  else (digest ++ List.replicate length 0).take length

/-- `unusedBits~length~digest~keys`, where `keys` verify it over `message`. -/
def signature (message : Bytes) (s : String) : Parser BitString := do
  let [unused, length, digest, keys] := s.splitOn "~" | failure
  let bytes := padded (← nat length) (← hex digest)
  let keys ← list "," hex keys
  modify fun f => { f with signatures := keys.map (·, message, bytes) ++ f.signatures }
  pure ⟨← nat unused, bytes⟩

/-- `algorithm bits dsaAnswer kemAnswer`, separated by `^`. -/
def spki (s : String) : Parser SubjectPublicKeyInfo := do
  let [algorithm, key, dsa, kem] := s.splitOn "^" | failure
  let key ← bitString key
  let (dsa, kem) := (← answer dsa, ← answer kem)
  modify fun f =>
    { f with keys := ((.mlDsa87, key.bytes), dsa) :: ((.mlKem1024, key.bytes), kem) :: f.keys }
  pure ⟨← algorithmId algorithm, key⟩

def publicKey (s : String) : Parser PublicKey := do
  let spki ← spki s
  let some algorithm := [Algorithm.mlDsa87, .mlKem1024].find? (·.identifier == spki.algorithm)
    | failure
  pure ⟨algorithm, spki.key.bytes⟩

def x509 (s : String) : Parser X509 := do
  let [version, serial, tbsAlgorithm, issuer, notBefore, notAfter, subject, key, issuerId,
    subjectId, extensions, tbsDer, algorithm, sig, decoded, proofs] := s.splitOn ";" | failure
  let (tbsDer, serial) := (← hex tbsDer, ← integer serial)
  let signatureValue ← signature tbsDer sig
  let decoded ← answer decoded
  let proofs ← (list "," · proofs) fun s => do
    let [ca, result] := s.splitOn "=" | failure
    pure ((tbsDer, signatureValue.bytes, ← hex ca), ← answer result)
  modify fun f => { f with
    decodedProofs := ((serial.octets, signatureValue.bytes), decoded) :: f.decodedProofs
    proofs := proofs ++ f.proofs }
  pure {
    version := ← nat version, serial, signature := ← algorithmId tbsAlgorithm
    issuer := ← name issuer, notBefore := ← nat notBefore, notAfter := ← nat notAfter
    subject := ← name subject, publicKey := ← spki key
    issuerUniqueId := ← opt bitString issuerId, subjectUniqueId := ← opt bitString subjectId
    extensions := ← list "&" extension extensions, tbsDer
    signatureAlgorithm := ← algorithmId algorithm, signatureValue }

/-- One extensionRequest value: `=extensions` or `!error`. -/
def extensionRequest (s : String) : Parser (Result (List Extension)) := do
  match ← tagged s with
  | ('=', s) => .ok <$> list "&" extension s
  | ('!', s) => do
    let .error error ← answer s | failure
    pure (.error error)
  | _ => failure

def certReq (s : String) : Parser CertReq := do
  let [subject, key, requests, infoDer, algorithm, sig] := s.splitOn ";" | failure
  let infoDer ← hex infoDer
  pure {
    subject := ← name subject, publicKey := ← spki key
    extensionRequests := ← list "#" extensionRequest requests, infoDer
    signatureAlgorithm := ← algorithmId algorithm, signatureValue := ← signature infoDer sig }

def usage (s : String) : Parser Usage :=
  match s.splitOn "|" with
  | ["ca", pathLen] => .ca <$> opt nat pathLen
  | ["ee", purposes] => .endEntity <$> list "," oid purposes
  | _ => failure

def template (s : String) : Parser Template := do
  let [subject, altNames, use, notBefore, notAfter] := s.splitOn ";" | failure
  pure ⟨⟨← name subject, ← list "," altName altNames⟩, ← usage use, ← nat notBefore, ← nat notAfter⟩

end Conformance
