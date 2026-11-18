import Pqcert.Types

/-!
# Specification: certificate contents

The rules a single certificate must satisfy, written from the specifications over the
raw extension list. Nothing here refers to the model.

* `Cnsa2`: the MUST rules of draft-jenkins-cnsa2-pkix-profile-07 sections 4, 6 and 7.
* `MtcAuthority`, `MtcCertificate`: what replaces them for Merkle Tree Certificates
  (draft-ietf-plants-merkle-tree-certs-08), as pqcert profiles them.
* `Rfc5280Fields`: the RFC 5280 rules that pqcert enforces on top of them.
* `LocalRules`: where pqcert is stricter than both documents.
-/

namespace Pqcert

namespace X509
variable (c : X509)

/-- The certificate contains this extension. -/
def Has (critical : Bool) (value : ExtensionValue) : Prop := ⟨critical, value⟩ ∈ c.extensions

/-- The certificate contains this extension, critical or not. -/
def HasValue (value : ExtensionValue) : Prop := ∃ critical, c.Has critical value

/-- basicConstraints is present and asserts cA. -/
def IsCa : Prop := ∃ pathLen, c.HasValue (.basicConstraints ⟨true, pathLen⟩)

def PathLen (n : Nat) : Prop := ∃ ca, c.HasValue (.basicConstraints ⟨ca, some n⟩)

def KeyUsage (bits : List KeyUsageBit) : Prop := c.HasValue (.keyUsage bits)

def Purposes (purposes : List Oid) : Prop := c.HasValue (.extendedKeyUsage purposes)

def AltNames (names : List GeneralName) : Prop := c.HasValue (.subjectAltName names)

def SubjectKeyId (id : Bytes) : Prop := c.HasValue (.subjectKeyId id)

def AuthorityKeyId (aki : AuthorityKeyIdentifier) : Prop := c.HasValue (.authorityKeyId aki)

/-- The keyIdentifier field of authorityKeyIdentifier. -/
def AuthorityKeyIdField (id : Bytes) : Prop :=
  ∃ aki, c.AuthorityKeyId aki ∧ aki.keyIdentifier = some id

/-- The certificate of a Merkle Tree CA. -/
def IsMtcCa : Prop := ∃ value, c.HasValue (.mtcCa value)

/-- The signature field holds a Merkle tree proof. -/
def HasProof : Prop := c.signatureAlgorithm.oid = .mtcProof

/-- Neither a Merkle Tree Certificate nor a Merkle Tree CA. -/
def Conventional : Prop := ¬c.IsMtcCa ∧ ¬c.HasProof

end X509

namespace Spec

/-- id-ml-dsa-87 with absent parameters. -/
def mlDsa87 : AlgorithmIdentifier := ⟨.mlDsa87, none⟩

/-- id-alg-ml-kem-1024 with absent parameters. -/
def mlKem1024 : AlgorithmIdentifier := ⟨.mlKem1024, none⟩

/-! ## The CNSA 2.0 profile -/

/-- Section 6. -/
structure BaseValues (c : X509) : Prop where
  /-- 6.1 -/
  signature : c.signature = mlDsa87
  /-- 6.1 -/
  signatureAlgorithm : c.signatureAlgorithm = mlDsa87
  /-- 6.2: a whole number of octets, of the length FIPS 204 gives for ML-DSA-87. -/
  signatureValue : c.signatureValue.unusedBits = 0 ∧ c.signatureValue.bytes.length = 4627
  /-- 6.3 -/
  version : c.version = 2
  /-- 6.4 -/
  publicKey : c.publicKey.algorithm = mlDsa87 ∨ c.publicKey.algorithm = mlKem1024

/-- keyUsage is present and critical, the `must` bits are set, and no bit outside
`must` and `may` is set. -/
def KeyUsageIs (c : X509) (must may : List KeyUsageBit) : Prop :=
  ∃ bits, c.Has true (.keyUsage bits) ∧ (∀ b ∈ must, b ∈ bits) ∧ ∀ b ∈ bits, b ∈ must ∨ b ∈ may

/-- certificatePolicies is either absent, or non-critical and asserts a policy. -/
def PoliciesAreAsserted (c : X509) : Prop :=
  ∀ critical oids, c.Has critical (.policies oids) → critical = false ∧ oids ≠ []

/-- RFC 5280 section 4.2.1.12: the key usage bits that may be consistent with each purpose. -/
def consistentBits : List (Oid × List KeyUsageBit) := [
  (.serverAuth, [.digitalSignature, .keyEncipherment, .keyAgreement]),
  (.clientAuth, [.digitalSignature, .keyAgreement]),
  (.codeSigning, [.digitalSignature]),
  (.emailProtection, [.digitalSignature, .nonRepudiation, .keyEncipherment, .keyAgreement]),
  (.timeStamping, [.digitalSignature, .nonRepudiation]),
  (.ocspSigning, [.digitalSignature, .nonRepudiation])]

/-- Purposes that RFC 5280 does not define are consistent with any key usage. -/
def Consistent (purpose : Oid) (bits : List KeyUsageBit) : Prop :=
  ∀ allowed, (purpose, allowed) ∈ consistentBits → ∃ b ∈ allowed, b ∈ bits

/-- Section 7.1. -/
structure SelfSignedCa (c : X509) : Prop where
  subjectKeyId : ∃ id, c.SubjectKeyId id
  keyUsage : KeyUsageIs c [.keyCertSign, .cRLSign] [.digitalSignature, .nonRepudiation]
  basicConstraints : c.Has true (.basicConstraints ⟨true, none⟩)

/-- Section 7.2, except authorityKeyIdentifier. -/
structure CaUsage (c : X509) : Prop where
  keyUsage : KeyUsageIs c [.keyCertSign, .cRLSign] [.digitalSignature, .nonRepudiation]
  basicConstraints : ∃ pathLen, c.Has true (.basicConstraints ⟨true, pathLen⟩)
  policies : PoliciesAreAsserted c

/-- Section 7.2. -/
structure NonSelfSignedCa (c : X509) : Prop extends CaUsage c where
  authorityKeyId : ∃ aki, c.AuthorityKeyId aki

/-- Section 7.3, except authorityKeyIdentifier. -/
structure EndEntityUsage (c : X509) : Prop where
  signatureKeyUsage :
    c.publicKey.algorithm = mlDsa87 → KeyUsageIs c [.digitalSignature] [.nonRepudiation]
  establishmentKeyUsage : c.publicKey.algorithm = mlKem1024 → KeyUsageIs c [.keyEncipherment] []
  purposes : ∃ purposes, c.Purposes purposes ∧ .anyExtendedKeyUsage ∉ purposes ∧
    ∀ p ∈ purposes, ∀ bits, c.KeyUsage bits → Consistent p bits
  policies : PoliciesAreAsserted c

/-- Section 7.3. -/
structure EndEntity (c : X509) : Prop extends EndEntityUsage c where
  authorityKeyId : ∃ aki, c.AuthorityKeyId aki

/-- The profile. Whether a certificate is self-signed depends on its signature, which
the profile check does not verify, so it is a parameter. -/
structure Cnsa2 (selfSigned : Prop) (c : X509) : Prop where
  /-- RFC 5280 section 4.2. It makes "the keyUsage extension" well defined. -/
  noDuplicates : (c.extensions.map (·.oid)).Nodup
  base : BaseValues c
  /-- 6.4: a CA key is a signature verification key. -/
  caKey : c.IsCa → c.publicKey.algorithm = mlDsa87
  selfSignedCa : c.IsCa → selfSigned → SelfSignedCa c
  nonSelfSignedCa : c.IsCa → ¬selfSigned → NonSelfSignedCa c
  endEntity : ¬c.IsCa → EndEntity c

/-- The certificate names itself as issuer and names no other key as authority. -/
def ClaimsSelfSigned (c : X509) : Prop :=
  c.issuer = c.subject ∧ ∀ id, c.AuthorityKeyIdField id → c.SubjectKeyId id

/-! ## Merkle Tree Certificates -/

/-- The unsigned trust anchor certificate of a Merkle Tree CA. -/
structure MtcAuthority (P : Primitives) (c : X509) : Prop where
  noDuplicates : (c.extensions.map (·.oid)).Nodup
  version : c.version = 2
  unsigned : c.signature = ⟨.unsigned, none⟩ ∧ c.signatureAlgorithm = ⟨.unsigned, none⟩ ∧
    c.signatureValue = ⟨0, []⟩
  parameters : ∃ value, c.Has true (.mtcCa value) ∧ value.signatureAlgorithm = mlDsa87 ∧
    2 ^ 48 ≤ value.minSerial ∧ 2 ^ 48 ≤ value.maxSerial
  subject : P.checkTrustAnchorName c.subject = .ok ()
  publicKey : c.publicKey.algorithm = mlDsa87
  basicConstraints : ∃ pathLen, c.Has true (.basicConstraints ⟨true, pathLen⟩)
  keyUsage : KeyUsageIs c [.keyCertSign] [.cRLSign, .digitalSignature, .nonRepudiation]

/-- A certificate that carries a proof. It follows sections 6.3 to 7.3 of the CNSA 2.0
profile, except that authorityKeyIdentifier is optional. -/
structure MtcCertificate (P : Primitives) (c : X509) : Prop where
  noDuplicates : (c.extensions.map (·.oid)).Nodup
  version : c.version = 2
  notMtcCa : ¬c.IsMtcCa
  algorithm : c.signature = ⟨.mtcProof, none⟩ ∧ c.signatureAlgorithm = ⟨.mtcProof, none⟩
  proof : c.signatureValue.unusedBits = 0 ∧ P.decodeProof c.serial c.signatureValue.bytes = .ok ()
  issuer : P.checkTrustAnchorName c.issuer = .ok ()
  notSelfIssued : c.issuer ≠ c.subject
  publicKey : c.publicKey.algorithm = mlDsa87 ∨ c.publicKey.algorithm = mlKem1024
  caKey : c.IsCa → c.publicKey.algorithm = mlDsa87
  ca : c.IsCa → CaUsage c
  endEntity : ¬c.IsCa → EndEntityUsage c

/-- The three kinds of certificate that pqcert reads. -/
inductive Conforms (P : Primitives) (c : X509) : Prop where
  | cnsa2 (notMtcCa : ¬c.IsMtcCa) (profile : Cnsa2 (ClaimsSelfSigned c) c)
  | mtcCertificate (profile : MtcCertificate P c)
  | mtcAuthority (profile : MtcAuthority P c)

/-! ## RFC 5280 -/

/-- The big-endian value of an octet string. -/
def unsignedValue (octets : Bytes) : Nat := octets.foldl (fun n b => 256 * n + b.toNat) 0

/-- The two's complement value of an INTEGER. -/
def integerValue (i : Integer) : Int :=
  if i.octets.head?.any (· ≥ 0x80) then unsignedValue i.octets - (256 : Int) ^ i.octets.length
  else unsignedValue i.octets

/-- Section 4.2.1.6. The syntax of strings and names is left to the primitives. -/
def ValidAltName (P : Primitives) : GeneralName → Prop
  | .dnsName text => P.isDnsName text = true
  | .rfc822Name text => P.isEmail text = true
  | .uri text => P.isUri text = true
  | .ipAddress octets => octets.length = 4 ∨ octets.length = 16
  | .directoryName name => name ≠ [] ∧ P.checkName name = .ok ()
  | .registeredId oid => P.isCanonicalOid oid = true
  | .other _ => True

structure Rfc5280Fields (P : Primitives) (c : X509) : Prop where
  /-- 4.1.2.2 -/
  serial : 0 < integerValue c.serial ∧ c.serial.octets.length ≤ 20
  /-- 4.1.2.4 -/
  issuer : c.issuer ≠ []
  /-- 4.1.2.6 -/
  caSubject : c.IsCa → c.subject ≠ []
  /-- 4.1.2.6 and 4.2.1.6 -/
  emptySubject : c.subject = [] → ∃ names, c.Has true (.subjectAltName names)
  /-- 4.1.2.8 -/
  uniqueIds : c.issuerUniqueId = none ∧ c.subjectUniqueId = none
  /-- 4.2: an unrecognized critical extension must be rejected. -/
  recognized : ∀ oid, ¬c.Has true (.other oid)
  /-- 4.2.1.1 -/
  authorityKeyId : ∀ critical aki, c.Has critical (.authorityKeyId aki) →
    critical = false ∧ aki.keyIdentifier ≠ none ∧ (aki.certIssuer = none ↔ aki.certSerial = none)
  /-- 4.2.1.2 -/
  subjectKeyId : ∀ id, ¬c.Has true (.subjectKeyId id)
  /-- 4.2.1.2. pqcert exempts Merkle Tree CAs. -/
  caSubjectKeyId : c.IsCa → ¬c.IsMtcCa → ∃ id, c.SubjectKeyId id
  /-- 4.2.1.4 -/
  policies : ∀ oids, c.HasValue (.policies oids) → oids ≠ [] ∧ oids.Nodup
  /-- 4.2.1.6 -/
  altNames : ∀ names, c.AltNames names → names ≠ [] ∧ ∀ name ∈ names, ValidAltName P name
  /-- 4.2.1.9 -/
  pathLen : ∀ n, c.PathLen n → c.IsCa
  /-- 4.2.1.12 -/
  purposes : ∀ purposes, c.Purposes purposes → purposes ≠ []

/-- None of the extensions that constrain names, policies, number resources or proxies. -/
def Unconstrained (c : X509) : Prop :=
  ∀ e ∈ c.extensions,
    e.oid ∉ [Oid.nameConstraints, .policyConstraints, .policyMappings, .inhibitAnyPolicy,
      .ipAddrBlocks, .autonomousSysIds, .ipAddrBlocksV2, .autonomousSysIdsV2, .proxyCertInfo]

/-! ## pqcert -/

structure LocalRules (P : Primitives) (c : X509) : Prop where
  /-- Every known extension decodes as canonical DER. RFC 5280 section 4.2 requires DER, but
  the decoder also refuses some valid values: OID arcs over 32 bits (such as 2.25 UUIDs),
  x400Address names, pathLenConstraint over 255 and MTC serial bounds over 64 bits. -/
  wellFormed : ∀ oid error, ¬c.HasValue (.malformed oid error)
  validity : c.notBefore ≤ c.notAfter
  issuerName : P.checkName c.issuer = .ok () ∨ (c.IsMtcCa ∧ c.issuer = unsignedIssuer)
  subjectName : P.checkName c.subject = .ok ()
  authorityCertIssuer : ∀ aki names, c.AuthorityKeyId aki → aki.certIssuer = some names →
    ∃ name, names = [.directoryName name] ∧
      (name = unsignedIssuer ∨ name ≠ [] ∧ P.checkName name = .ok ())
  wholeKey : c.publicKey.key.unusedBits = 0
  signatureKey :
    c.publicKey.algorithm = mlDsa87 → P.checkKey .mlDsa87 c.publicKey.key.bytes = .ok ()
  establishmentKey :
    c.publicKey.algorithm = mlKem1024 → P.checkKey .mlKem1024 c.publicKey.key.bytes = .ok ()
  /-- The profile does not require this of self-signed CAs. -/
  policies : ∀ oids, ¬c.Has true (.policies oids)
  /-- A compliance gap: section 7.2 requires relying parties to process three of these. -/
  unconstrained : Unconstrained c

end Spec
end Pqcert
