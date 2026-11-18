import Pqcert.Model.Request
import Pqcert.Spec.Request
import Pqcert.Proofs.Profile

/-!
# What `Request::from_der` accepts
-/

namespace Pqcert

open Spec Extensions

variable {P : Primitives}

private theorem fromGeneralName_eq_ok {general : GeneralName} {name : AltName} :
    AltName.fromGeneralName P general = .ok (some name) ↔
      generalName name = general ∧ ValidAltName P general := by
  cases general <;> cases name <;>
    simp [AltName.fromGeneralName, generalName, ValidAltName] <;> grind

private theorem requestedAltNames_eq_ok {e : Extensions} {names : List AltName} :
    requestedAltNames P e = .ok names ↔
      names.map generalName = (e.subjectAltName.map (·.value)).getD [] ∧
        ∀ name ∈ names, ValidAltName P (generalName name) := by
  unfold requestedAltNames
  generalize (e.subjectAltName.map (·.value)).getD [] = requested
  induction requested generalizing names with
  | nil => cases names <;> simp [collect]
  | cons first rest ih =>
    simp only [collect, bind_eq_ok, okOr_eq_ok, Except.ok.injEq, exists_eq_right,
      fromGeneralName_eq_ok, ih]
    cases names <;> grind

private theorem requests_iff {list : List Extension} {names : List GeneralName} :
    (∃ e, decode list = .ok e ∧ names = (e.subjectAltName.map (·.value)).getD []) ↔
      Requests list names := by
  constructor
  · rintro ⟨e, he, rfl⟩
    have h := decode_decodes he
    refine ⟨h.nodup, h.wellFormed, fun _ _ hm => ?_, fun absent => ?_⟩
    · rw [h.subjectAltName.value.mpr ⟨_, hm⟩]; rfl
    · cases hs : e.subjectAltName
      · rfl
      · exact absurd (h.subjectAltName.eq_some.mp hs) (absent _ _)
  · intro r
    obtain ⟨e, he⟩ := decode_isOk r.noDuplicates r.wellFormed
    have h := (decode_decodes he).subjectAltName
    refine ⟨e, he, ?_⟩
    cases hs : e.subjectAltName
    · exact r.absent fun _ _ hm => by simp [(h _ _).mpr hm] at hs
    · exact r.present _ _ (h.eq_some.mp hs)

/-- **The request parser accepts exactly** the valid requests, and returns their names. -/
theorem Request.fromCertReq_eq_ok_iff {req : CertReq} {request : Request} :
    Request.fromCertReq P req = .ok request ↔ ValidRequest P req request := by
  have requested {names : List AltName} :
      (∃ e, requestedExtensions req = .ok e ∧
        names.map generalName = (e.subjectAltName.map (·.value)).getD []) ↔
      (req.extensionRequests = [] ∧ names = []) ∨ ∃ extensions,
        req.extensionRequests = [.ok extensions] ∧ Requests extensions (names.map generalName) := by
    unfold requestedExtensions
    rcases req.extensionRequests with _ | ⟨_ | _, _ | _⟩ <;> simp [← requests_iff]
  simp only [fromCertReq, bind_eq_ok, exists_unit, PublicKey.fromSpki_eq_ok, verifyEnvelope_eq_ok,
    ensure_eq_ok, pure_eq_ok, Except.ok.injEq, requestedAltNames_eq_ok]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨spki, key⟩, ⟨alg, whole, rfl, verifies⟩, name, e, he, _, ⟨same, valid⟩,
      named, rfl⟩
    exact ⟨rfl, spki, key, alg, whole, verifies, ⟨rfl, name⟩, requested.mp ⟨e, he, same⟩, valid,
      fun empty => by simpa [show req.subject = [] from empty] using named⟩
  · obtain ⟨⟨_, names⟩, _, _⟩ := request
    rintro ⟨rfl, spki, key, alg, whole, verifies, ⟨rfl, name⟩, h, valid, named⟩
    obtain ⟨e, he, same⟩ := requested.mpr h
    exact ⟨⟨.mlDsa87, _⟩, ⟨spki, key⟩, ⟨alg, whole, rfl, verifies⟩, name, e, he, _, ⟨same, valid⟩,
      by simpa [Decidable.or_iff_not_imp_left] using named, rfl⟩

end Pqcert
