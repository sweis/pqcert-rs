import Pqcert.Model.Key

/-!
# Extensions and alternative names

Model of `src/extensions.rs` and of `AltName` in `src/name.rs`.
-/

namespace Pqcert

/-- Models `AltName::to_general_name`. -/
def AltName.toGeneralName (name : AltName) : Result GeneralName :=
  let ia5 (text : Bytes) : Result Unit := require (text.all (· < 0x80)) .name
  match name with
  | .dns text => do ia5 text; pure (.dnsName text)
  | .ip octets => pure (.ipAddress octets)
  | .email text => do ia5 text; pure (.rfc822Name text)
  | .uri text => do ia5 text; pure (.uri text)

/-- Models `AltName::from_general_name`. -/
def AltName.fromGeneralName (P : Primitives) : GeneralName → Result (Option AltName)
  | .dnsName text => do
    ensure (P.isDnsName text) "invalid DNS name in subjectAltName"
    pure (some (.dns text))
  | .ipAddress octets => do
    ensure (octets.length == 4 || octets.length == 16) "invalid IP address in subjectAltName"
    pure (some (.ip octets))
  | .rfc822Name text => do
    ensure (P.isEmail text) "invalid email in subjectAltName"
    pure (some (.email text))
  | .uri text => do
    ensure (P.isUri text) "invalid URI in subjectAltName"
    pure (some (.uri text))
  | _ => pure none

/-- Models `Decoded<T>`. -/
structure Decoded (α : Type) where
  critical : Bool
  value : α

/-- Models `Extensions`. -/
structure Extensions where
  basicConstraints : Option (Decoded BasicConstraints) := none
  keyUsage : Option (Decoded (List KeyUsageBit)) := none
  extendedKeyUsage : Option (Decoded (List Oid)) := none
  subjectAltName : Option (Decoded (List GeneralName)) := none
  subjectKeyId : Option (Decoded Bytes) := none
  authorityKeyId : Option (Decoded AuthorityKeyIdentifier) := none
  policies : Option (Decoded (List Oid)) := none
  mtcCa : Option (Decoded MtcCa) := none
  other : List Extension := []

/-- Models the loop in `all_distinct`. -/
def allDistinctFrom {α : Type} [DecidableEq α] (seen : List α) : List α → Bool
  | [] => true
  | item :: rest => !seen.contains item && allDistinctFrom (item :: seen) rest

/-- Models `all_distinct`. -/
def allDistinct {α : Type} [DecidableEq α] (items : List α) : Bool := allDistinctFrom [] items

namespace Extensions

/-- Models the body of the loop in `Extensions::decode`. -/
def insert (out : Extensions) (ext : Extension) : Result Extensions :=
  match ext.value with
  | .basicConstraints v => pure { out with basicConstraints := some ⟨ext.critical, v⟩ }
  | .keyUsage v => pure { out with keyUsage := some ⟨ext.critical, v⟩ }
  | .extendedKeyUsage v => pure { out with extendedKeyUsage := some ⟨ext.critical, v⟩ }
  | .subjectAltName v => pure { out with subjectAltName := some ⟨ext.critical, v⟩ }
  | .subjectKeyId v => pure { out with subjectKeyId := some ⟨ext.critical, v⟩ }
  | .authorityKeyId v => pure { out with authorityKeyId := some ⟨ext.critical, v⟩ }
  | .policies v => pure { out with policies := some ⟨ext.critical, v⟩ }
  | .mtcCa v => pure { out with mtcCa := some ⟨ext.critical, v⟩ }
  | .malformed _ error => throw error
  | .other _ => pure { out with other := out.other ++ [ext] }

/-- Models the loop in `Extensions::decode`. -/
def insertAll (out : Extensions) : List Extension → Result Extensions
  | [] => pure out
  | ext :: rest => do insertAll (← out.insert ext) rest

/-- Models `Extensions::decode`. -/
def decode (extensions : List Extension) : Result Extensions := do
  ensure (allDistinct (extensions.map (·.oid))) "duplicate extension"
  insertAll {} extensions

variable (e : Extensions)

/-- Models `Extensions::is_ca`. -/
def isCa : Bool := e.basicConstraints.any (·.value.ca)

/-- Models `Extensions::path_len`. -/
def pathLen : Option Nat := e.basicConstraints.bind (·.value.pathLen)

/-- Models `Extensions::purposes`. -/
def purposes : Option (List Oid) := e.extendedKeyUsage.map (·.value)

/-- Models `Extensions::subject_key_id`. -/
def subjectKeyIdBytes : Option Bytes := e.subjectKeyId.map (·.value)

/-- Models `Extensions::authority_key_id`. -/
def authorityKeyIdBytes : Option Bytes := e.authorityKeyId.bind (·.value.keyIdentifier)

end Extensions

/-- The `match usage` in `encode_subject_extensions`. -/
def encodeUsageExtensions (algorithm : Algorithm) : Usage → Result (List Extension)
  | .ca pathLen =>
    pure [⟨true, .basicConstraints ⟨true, pathLen⟩⟩, ⟨true, .keyUsage [.keyCertSign, .cRLSign]⟩]
  | .endEntity purposes => do
    let keyUsage : KeyUsageBit :=
      match algorithm with
      | .mlDsa87 => .digitalSignature
      | .mlKem1024 => .keyEncipherment
    let extensions : List Extension := [⟨true, .keyUsage [keyUsage]⟩]
    if purposes.isEmpty then
      pure extensions
    else
      ensure (allDistinct purposes) "duplicate extended key usage"
      ensure (!purposes.contains .anyExtendedKeyUsage) "anyExtendedKeyUsage must not be asserted"
      let critical := purposes.contains .timeStamping
      ensure (!critical || purposes.length == 1) "time stamping must be the only purpose"
      pure (extensions ++ [⟨critical, .extendedKeyUsage purposes⟩])

/-- Models `encode_subject_extensions`. -/
def encodeSubjectExtensions (algorithm : Algorithm) (subject : Subject) (usage : Usage) :
    Result (List Extension) := do
  let extensions ← encodeUsageExtensions algorithm usage
  if subject.altNames.isEmpty then
    pure extensions
  else
    let names ← collect AltName.toGeneralName subject.altNames
    pure (extensions ++ [⟨subject.name.isEmpty, .subjectAltName names⟩])

end Pqcert
