import Pqcert.Spec.Path

/-!
# Specification: generated certificates

What a certificate from `self_sign` or `issue` must say. Nothing here refers to the model.
-/

namespace Pqcert.Spec

def subjectPublicKeyInfo (key : PublicKey) : SubjectPublicKeyInfo :=
  match key.algorithm with
  | .mlDsa87 => ⟨mlDsa87, 0, key.bytes⟩
  | .mlKem1024 => ⟨mlKem1024, 0, key.bytes⟩

def generalName : AltName → GeneralName
  | .dns text => .dnsName text
  | .ip octets => .ipAddress octets
  | .email text => .rfc822Name text
  | .uri text => .uri text

/-- The least key usage that the profile allows for each kind of certificate. -/
def leastKeyUsage : Usage → Algorithm → List KeyUsageBit
  | .ca _, _ => [.keyCertSign, .cRLSign]
  | .endEntity _, .mlDsa87 => [.digitalSignature]
  | .endEntity _, .mlKem1024 => [.keyEncipherment]

/-- The certificate says what the template says and nothing more. -/
structure Reflects (P : Primitives) (t : Template) (key : PublicKey) (c : X509) : Prop where
  /-- The signed message is the encoding of the fields below. -/
  encoded : c.tbsDer = P.encodeTbs c.toTbsCertificate
  subject : c.subject = t.subject.name
  validity : c.notBefore = t.notBefore ∧ c.notAfter = t.notAfter
  publicKey : c.publicKey = subjectPublicKeyInfo key
  isCa : c.IsCa ↔ ∃ pathLen, t.usage = .ca pathLen
  pathLen : ∀ n, c.PathLen n ↔ t.usage = .ca (some n)
  purposes : ∀ purposes, c.Purposes purposes ↔ t.usage = .endEntity purposes
  keyUsage : ∀ bits, c.KeyUsage bits ↔ bits = leastKeyUsage t.usage key.algorithm
  altNames : ∀ names, c.AltNames names ↔ names ≠ [] ∧ names = t.subject.altNames.map generalName
  subjectKeyId : ∀ id, c.SubjectKeyId id ↔ id = P.keyId key.bytes
  nothingElse : ∀ e ∈ c.extensions, e.oid ∈ [Oid.basicConstraints, .keyUsage, .extendedKeyUsage,
    .subjectAltName, .subjectKeyId, .authorityKeyId]
  /-- RFC 3161 section 2.3. -/
  timeStamping : ∀ critical purposes, c.Has critical (.extendedKeyUsage purposes) →
    .timeStamping ∈ purposes → critical = true ∧ purposes = [.timeStamping]

/-- Both ends are inclusive, so the certificate is valid for at most 180 days. -/
def ShortLived (c : X509) : Prop :=
  c.notBefore ≤ c.notAfter ∧ c.notAfter < c.notBefore + 180 * 86400

/-- `c` is a valid next link below `issuer`. -/
structure IssuedUnder (P : Primitives) (c issuer : X509) : Prop where
  name : c.issuer = issuer.subject
  signature : SignedBy P c issuer
  keyIds : KeyIdsChain c issuer
  issuerIsCa : issuer.IsCa
  issuerSigns : ¬issuer.IsMtcCa
  purposes : AllowsPurposes issuer c
  validity : issuer.notBefore ≤ c.notBefore ∧ c.notAfter ≤ issuer.notAfter
  /-- A self-issued certificate would not count against pathLenConstraint. -/
  notSelfIssued : P.namesAreSimilar c.subject c.issuer = false
  pathLen : c.IsCa → ∃ n, c.PathLen n ∧ n ≤ 4 ∧ ∀ limit, issuer.PathLen limit → n < limit

/-- Signing with this key succeeds, and the signature has the right length and verifies. -/
def SignsCorrectly (P : Primitives) (key : PrivateKey) : Prop :=
  key.publicKey.algorithm = .mlDsa87 ∧ ∀ message, ∃ signature,
    P.sign key.seed message = some signature ∧ signature.length = 4627 ∧
      P.verify key.publicKey.bytes message signature = true

def IsAscii : AltName → Prop
  | .dns text | .email text | .uri text => ∀ b ∈ text, b < 0x80
  | .ip _ => True

/-- The templates that can be issued for `key`, given a suitable issuer. -/
structure Issuable (P : Primitives) (t : Template) (key : PublicKey) : Prop where
  lifetime : t.notBefore ≤ t.notAfter ∧ t.notAfter < t.notBefore + 180 * 86400
  /-- 9999-12-31T23:59:59Z -/
  encodable : t.notAfter ≤ 253402300799
  validKey : P.checkKey key.algorithm key.bytes = .ok ()
  name : P.checkName t.subject.name = .ok ()
  named : t.subject.name = [] → t.subject.altNames ≠ []
  altNames : ∀ name ∈ t.subject.altNames, IsAscii name ∧ ValidAltName P (generalName name)
  ca : ∀ pathLen, t.usage = .ca pathLen → key.algorithm = .mlDsa87 ∧ t.subject.name ≠ []
  endEntity : ∀ purposes, t.usage = .endEntity purposes →
    purposes ≠ [] ∧ purposes.Nodup ∧ .anyExtendedKeyUsage ∉ purposes ∧
    (.timeStamping ∈ purposes → purposes = [.timeStamping]) ∧
    ∀ p ∈ purposes, Consistent p (leastKeyUsage t.usage key.algorithm)

/-- A CA template asks for a pathLenConstraint of at most 4 and below the issuer's. -/
def PathLenAllowed (usage : Usage) (issuer : X509) : Prop :=
  ∀ pathLen, usage = .ca pathLen →
    ∃ n, pathLen = some n ∧ n ≤ 4 ∧ ∀ limit, issuer.PathLen limit → n < limit

/-- `c` is the certificate to produce. Only the serial number's value and harmless details
of the extensions, such as their order, are left open. -/
structure Intended (P : Primitives) (signer : PrivateKey) (issuer : Name)
    (IsAuthorityKeyId : Bytes → Prop) (t : Template) (key : PublicKey) (c : X509) : Prop where
  reflects : Reflects P t key c
  conforms : Cnsa2 (ClaimsSelfSigned c) c ∧ Rfc5280Fields P c ∧ LocalRules P c
  decoded : ∀ oid, ¬c.HasValue (.other oid)
  signature : P.sign signer.seed c.tbsDer = some c.signatureValue.bytes
  serial : c.serial.octets.length = 20
  issuer : c.issuer = issuer
  authorityKeyId : ∀ aki, c.AuthorityKeyId aki →
    ∃ id, IsAuthorityKeyId id ∧ aki = ⟨some id, none, none⟩

/-- The call succeeds, unless the DER layer refuses the intended certificate. -/
def SucceedsIfDecodable {α : Type} (P : Primitives) (intended : X509 → Prop) (result : Result α) :
    Prop :=
  (∃ a, result = .ok a) ∨
    ∃ c error, intended c ∧ P.decodeOwn c = .error error ∧ result = .error error

end Pqcert.Spec
