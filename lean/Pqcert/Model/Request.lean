import Pqcert.Model.Extensions

/-!
# Certificate requests

Model of `Request::from_der` in `src/request.rs`.
-/

namespace Pqcert

/-- Models `requested_extensions`. -/
def requestedExtensions (req : CertReq) : Result Extensions :=
  match req.extensionRequests with
  | [] => pure {}
  | [value] => do Extensions.decode (← value)
  | _ => throw (.profile "more than one extensionRequest")

variable (P : Primitives)

/-- Models `requested_alt_names`. -/
def requestedAltNames (extensions : Extensions) : Result (List AltName) :=
  collect
    (fun name => do
      okOr (← AltName.fromGeneralName P name)
        (.profile "only DNS, IP, email and URI alternative names can be requested"))
    ((extensions.subjectAltName.map (·.value)).getD [])

/-- Models `Request::from_der` after the outer `decode_canonical`. -/
def Request.fromCertReq (req : CertReq) : Result Request := do
  let publicKey ← PublicKey.fromSpki P req.publicKey
  verifyEnvelope P req.infoDer req.signatureAlgorithm req.signatureValue publicKey
  P.checkName req.subject
  let altNames ← requestedAltNames P (← requestedExtensions req)
  ensure (!req.subject.isEmpty || !altNames.isEmpty)
    "a request needs a subject or an alternative name"
  pure ⟨⟨req.subject, altNames⟩, publicKey⟩

end Pqcert
