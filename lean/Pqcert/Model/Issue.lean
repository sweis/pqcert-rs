import Pqcert.Model.Verify

/-!
# Certificate creation

Model of `src/issue.rs`.
-/

namespace Pqcert

def MAX_LIFETIME_DAYS : Nat := 180

def MAX_PATH_LEN : Nat := 4

/-- 9999-12-31T23:59:59Z, the last time that `DateTime::from_unix_duration` accepts. -/
def MAX_TIME : Nat := 253402300799

/-- The 20 octets that `random_serial` draws. -/
structure SerialRandomness where
  first : UInt8
  rest : Bytes
  rest_length : rest.length = 19

theorem serial_first_octet (b : UInt8) :
    0x40 ≤ ((b &&& 0x7f) ||| 0x40) ∧ ((b &&& 0x7f) ||| 0x40) < 0x80 := by
  have all : ∀ n : Fin 256, 0x40 ≤ ((UInt8.ofNat n &&& 0x7f) ||| 0x40) ∧
      ((UInt8.ofNat n &&& 0x7f) ||| 0x40) < 0x80 := by decide +kernel
  simpa using all ⟨b.toNat, b.toNat_lt⟩

/-- Models `random_serial`. -/
def randomSerial (random : SerialRandomness) : Integer where
  octets := ((random.first &&& 0x7f) ||| 0x40) :: random.rest
  minimal := by
    obtain ⟨low, high⟩ := serial_first_octet random.first
    generalize (random.first &&& 0x7f) ||| 0x40 = a at low high
    have : a ≠ 0 := by rintro rfl; revert low; decide
    have : a ≠ 0xff := by rintro rfl; revert high; decide
    cases random.rest <;> simp [isMinimalInteger, *]

/-- The `authority_key_id` expression in `build`. -/
def authorityKeyIdFor (issuer : Option Certificate) (usage : Usage) (subjectKeyId : Bytes) :
    Option Bytes :=
  match issuer, usage with
  | some issuer, _ => issuer.extensions.subjectKeyIdBytes
  | none, .endEntity _ => some subjectKeyId
  | none, .ca _ => none

/-- Models `key_id_extensions`. -/
def keyIdExtensions (subjectKeyId : Bytes) (authorityKeyId : Option Bytes) : List Extension :=
  ⟨false, .subjectKeyId subjectKeyId⟩ ::
    match authorityKeyId with
    | some id => [⟨false, .authorityKeyId ⟨some id, none, none⟩⟩]
    | none => []

variable (P : Primitives)

/-- Models `build`, with `encode_tbs` inlined. `u64::saturating_sub` is subtraction on `Nat`. -/
def build (signer : PrivateKey) (issuer : Option Certificate) (publicKey : PublicKey)
    (template : Template) (serial : Integer) : Result Certificate := do
  let subjectKeyId := P.keyId publicKey.bytes
  let authorityKeyId := authorityKeyIdFor issuer template.usage subjectKeyId
  require (!(template.notAfter - template.notBefore ≥ MAX_LIFETIME_DAYS * 86400)) .lifetime
  let extensions ← encodeSubjectExtensions publicKey.algorithm template.subject template.usage
  ensure (template.notBefore ≤ MAX_TIME) "validity must end by the year 9999"
  ensure (template.notAfter ≤ MAX_TIME) "validity must end by the year 9999"
  let tbs : TbsCertificate := {
    version := 2
    serial
    signature := Algorithm.mlDsa87.identifier
    issuer := (issuer.map (·.inner.subject)).getD template.subject.name
    notBefore := template.notBefore
    notAfter := template.notAfter
    subject := template.subject.name
    publicKey := publicKey.toSpki
    issuerUniqueId := none
    subjectUniqueId := none
    extensions := extensions ++ keyIdExtensions subjectKeyId authorityKeyId }
  let tbsDer := P.encodeTbs tbs
  let signature ← signer.sign P tbsDer
  let signed : X509 := ⟨tbs, tbsDer, Algorithm.mlDsa87.identifier, ⟨0, signature⟩⟩
  P.decodeOwn signed
  Certificate.fromX509 P signed

/-- Models `self_sign`. -/
def selfSign (key : PrivateKey) (template : Template) (random : SerialRandomness) :
    Result Certificate :=
  build P key none key.publicKey template (randomSerial random)

/-- Models `check_path_len`. -/
def checkPathLen (pathLen issuerPathLen : Option Nat) : Result Unit := do
  require (issuerPathLen != some 0) (.path "issuer may not issue CA certificates")
  require (!issuerPathLen.any fun limit => pathLen.all (· ≥ limit))
    (.path "path length must be below the issuer's")
  require (!pathLen.all (· > MAX_PATH_LEN)) .pathLen

/-- The `if let Usage::Ca` in `check_issuer`. -/
def checkUsagePathLen (usage : Usage) (issuerPathLen : Option Nat) : Result Unit :=
  match usage with
  | .ca pathLen => checkPathLen pathLen issuerPathLen
  | .endEntity _ => pure ()

/-- Models `check_issuer`. -/
def checkIssuer (issuerKey : PrivateKey) (issuer : Certificate) (template : Template) :
    Result Unit := do
  require (issuerKey.publicKey == issuer.publicKey)
    (.key "private key does not match the CA certificate")
  require issuer.extensions.isCa (.path "issuer is not a CA")
  checkUsagePathLen template.usage issuer.extensions.pathLen
  require (!P.namesAreSimilar template.subject.name issuer.inner.subject)
    (.path "subject must differ from the issuer's subject")

/-- Models `check_terms`. -/
def checkTerms (issuer cert : Certificate) : Result Unit := do
  checkValidity issuer cert.inner.notBefore
  checkValidity issuer cert.inner.notAfter
  checkMayCertify issuer cert

/-- Models `issue`. -/
def issue (issuerKey : PrivateKey) (issuer : Certificate) (publicKey : PublicKey)
    (template : Template) (random : SerialRandomness) : Result Certificate := do
  require issuer.extensions.mtcCa.isNone
    (.mtc "a Merkle Tree CA must not sign certificates directly")
  checkIssuer P issuerKey issuer template
  let cert ← build P issuerKey (some issuer) publicKey template (randomSerial random)
  checkTerms issuer cert
  checkIssuedBy P [] cert issuer
  pure cert

end Pqcert
