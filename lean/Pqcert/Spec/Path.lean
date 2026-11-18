import Pqcert.Spec.Profile

/-!
# Specification: certification paths

`Rfc5280Path` states RFC 5280 section 6.1 as conditions on the whole path, and
`LocalPathRules` states what pqcert requires beyond it. Nothing here refers to the model.

Paths are in RFC order: the first certificate is issued by the trust anchor and the
last is the target.
-/

namespace Pqcert.Spec

/-- `c` carries an ML-DSA-87 signature over its TBSCertificate that verifies under the
key in `issuer`. -/
structure SignedBy (P : Primitives) (c issuer : X509) : Prop where
  keyAlgorithm : issuer.publicKey.algorithm = mlDsa87
  wholeKey : issuer.publicKey.key.unusedBits = 0
  signatureAlgorithm : c.signatureAlgorithm = mlDsa87
  wholeSignature : c.signatureValue.unusedBits = 0
  verifies : P.verify issuer.publicKey.key.bytes c.tbsDer c.signatureValue.bytes = true

/-- A Merkle Tree CA authenticates certificates by proof, checked against the trusted
`subtrees`, and any other issuer by signature. -/
def Authenticates (P : Primitives) (subtrees : List TrustedSubtree) (issuer c : X509) : Prop :=
  (¬issuer.IsMtcCa ∧ SignedBy P c issuer) ∨
    (issuer.IsMtcCa ∧ c.HasProof ∧ P.verifyProof c issuer subtrees = .ok ())

/-- RFC 5280 section 3.2. -/
def SelfSigned (P : Primitives) (c : X509) : Prop := c.issuer = c.subject ∧ SignedBy P c c

def ValidAt (c : X509) (now : Nat) : Prop := c.notBefore ≤ now ∧ now ≤ c.notAfter

/-- The name comparison that pqcert uses: equality of encodings. -/
abbrev exactMatch (a b : Name) : Bool := a == b

/-- Each certificate in the path, paired with the one before it: `(issuer, issued)`. -/
def links (anchor : X509) (path : List X509) : List (X509 × X509) := (anchor :: path).zip path

/-- RFC 5280 section 4.2.1.9: each pathLenConstraint bounds the number of
non-self-issued intermediates that follow it. -/
def PathLenRespected (sameName : Name → Name → Bool) (intermediates : List X509) : Prop :=
  ∀ above c below, intermediates = above ++ c :: below → ∀ n, c.PathLen n →
    below.countP (fun d => !sameName d.issuer d.subject) ≤ n

/-- RFC 5280 section 6.1 with any-policy as the initial policy set, the three initial
flags unset, and no initial subtrees. `sameName` is the name comparison.

Revocation (6.1.3 (a)(3)) is left out. `ValidChain` says that no certificate repeats. -/
structure Rfc5280Path (P : Primitives) (subtrees : List TrustedSubtree)
    (sameName : Name → Name → Bool) (anchor : X509) (path : List X509) (now : Nat) : Prop where
  /-- 6.1.3 (a)(1), as section 7.2 of the Merkle Tree Certificates draft extends it. -/
  signatures : ∀ link ∈ links anchor path, Authenticates P subtrees link.1 link.2
  /-- 6.1.3 (a)(2) -/
  validity : ∀ c ∈ path, ValidAt c now
  /-- 6.1.3 (a)(4) -/
  names : ∀ link ∈ links anchor path, sameName link.2.issuer link.1.subject = true
  /-- 6.1.4 (k) -/
  intermediatesAreCas : ∀ c ∈ path.dropLast, c.version = 2 ∧ c.IsCa
  /-- 6.1.4 (l) and (m) -/
  pathLen : PathLenRespected sameName path.dropLast
  /-- 6.1.4 (n) -/
  keyCertSign : ∀ c ∈ path.dropLast, ∀ bits, c.KeyUsage bits → .keyCertSign ∈ bits
  /-- 6.1.4 (o) and 6.1.5 (f) -/
  recognized : ∀ c ∈ path, ∀ oid, ¬c.Has true (.other oid)
  /-- Without these extensions the subtrees never change and `explicit_policy` stays
  above zero, so the name and policy steps cannot fail. -/
  unconstrained : ∀ c ∈ path, Unconstrained c

/-- The authorityKeyIdentifier of `c` identifies `issuer`. -/
structure KeyIdsChain (c issuer : X509) : Prop where
  agree : ∀ a s, c.AuthorityKeyIdField a → issuer.SubjectKeyId s → a = s
  present : c ≠ issuer → ¬c.HasProof → (∃ a, c.AuthorityKeyIdField a) ∧ ∃ s, issuer.SubjectKeyId s
  serial : ∀ aki serial, c.AuthorityKeyId aki → aki.certSerial = some serial →
    serial = issuer.serial
  name : ∀ aki names, c.AuthorityKeyId aki → aki.certIssuer = some names →
    .directoryName issuer.issuer ∈ names

/-- If `ca` limits purposes, every purpose that `target` lists is among them, and a target
that lists none can sign only certificates and CRLs. -/
def AllowsPurposes (ca target : X509) : Prop :=
  ∀ allowed, ca.Purposes allowed → .anyExtendedKeyUsage ∈ allowed ∨
    ((∀ purposes, target.Purposes purposes → ∀ p ∈ purposes, p ∈ allowed) ∧
      ((∀ purposes, ¬target.Purposes purposes) → ∀ bits, target.KeyUsage bits →
        .digitalSignature ∉ bits ∧ .nonRepudiation ∉ bits))

structure LocalPathRules (P : Primitives) (anchor : X509) (path : List X509) (now : Nat) :
    Prop where
  /-- The certificate of a Merkle Tree CA is unsigned. -/
  anchorSelfSigned : ¬anchor.IsMtcCa → SelfSigned P anchor ∧ KeyIdsChain anchor anchor
  anchorValidity : ValidAt anchor now
  anchorIsCa : path ≠ [] → anchor.IsCa
  anchorPathLen : ∀ n, anchor.PathLen n →
    path.dropLast.countP (fun d => !exactMatch d.issuer d.subject) ≤ n
  keyIds : ∀ link ∈ links anchor path, KeyIdsChain link.2 link.1
  purposes : ∀ target ∈ path.getLast?, ∀ ca ∈ anchor :: path.dropLast, AllowsPurposes ca target

/-- `chain` lists the target first and may end with the anchor. -/
def Presents (chain : List X509) (anchor : X509) (path : List X509) : Prop :=
  chain.reverse = path ∨ chain.reverse = anchor :: path

/-- `chain` has 1 to 8 distinct certificates and presents a valid path from `anchor`. -/
structure ValidChain (P : Primitives) (subtrees : List TrustedSubtree)
    (sameName : Name → Name → Bool) (chain : List X509) (anchor : X509) (now : Nat) : Prop where
  nonempty : chain ≠ []
  bounded : chain.length ≤ 8
  /-- RFC 5280 section 6.1: a certificate must not appear more than once. -/
  distinct : chain.Nodup
  path : ∃ path, Presents chain anchor path ∧
    Rfc5280Path P subtrees sameName anchor path now ∧ LocalPathRules P anchor path now

end Pqcert.Spec
