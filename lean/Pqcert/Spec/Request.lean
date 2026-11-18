import Pqcert.Spec.Issue

/-!
# Specification: certificate requests

What `Request::from_der` accepts and returns. Nothing here refers to the model.
-/

namespace Pqcert.Spec

/-- `names` are the alternative names in a well-formed list of extensions. -/
structure Requests (extensions : List Extension) (names : List GeneralName) : Prop where
  noDuplicates : (extensions.map (·.oid)).Nodup
  wellFormed : ∀ critical oid error, ⟨critical, .malformed oid error⟩ ∉ extensions
  present : ∀ critical value, ⟨critical, .subjectAltName value⟩ ∈ extensions → names = value
  absent : (∀ critical value, ⟨critical, .subjectAltName value⟩ ∉ extensions) → names = []

structure ValidRequest (P : Primitives) (req : CertReq) (request : Request) : Prop where
  algorithm : request.publicKey.algorithm = .mlDsa87
  publicKey : req.publicKey = subjectPublicKeyInfo request.publicKey
  validKey : P.checkKey .mlDsa87 request.publicKey.bytes = .ok ()
  signatureAlgorithm : req.signatureAlgorithm = mlDsa87
  wholeSignature : req.signatureValue.unusedBits = 0
  verifies : P.verify request.publicKey.bytes req.infoDer req.signatureValue.bytes = true
  name : request.subject.name = req.subject ∧ P.checkName req.subject = .ok ()
  /-- At most one extensionRequest value, and the result holds exactly its names. -/
  requested : (req.extensionRequests = [] ∧ request.subject.altNames = []) ∨
    ∃ extensions, req.extensionRequests = [.ok extensions] ∧
      Requests extensions (request.subject.altNames.map generalName)
  altNames : ∀ name ∈ request.subject.altNames, ValidAltName P (generalName name)
  named : request.subject.name = [] → request.subject.altNames ≠ []

end Pqcert.Spec
