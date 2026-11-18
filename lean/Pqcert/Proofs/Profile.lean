import Pqcert.Model.Profile
import Pqcert.Proofs.Key
import Pqcert.Proofs.Extensions

/-!
# The profile check accepts exactly the specified certificates
-/

namespace Pqcert

open Spec Extensions

/-! ## From decoded fields to the raw list -/

@[simp] theorem ifSome_eq_ok {α : Type} {x : Option α} {f : α → Result Unit} :
    ifSome x f = .ok () ↔ ∀ a, x = some a → f a = .ok () := by
  cases x <;> simp [ifSome]

section
variable {α : Type} {list : List Extension} {mk : α → ExtensionValue} {field : Option (Decoded α)}

theorem Holds.eq_some (h : Holds list mk field) {d : Decoded α} :
    field = some d ↔ ⟨d.critical, mk d.value⟩ ∈ list := h d.critical d.value

theorem Holds.isSome (h : Holds list mk field) :
    field.isSome = true ↔ ∃ value critical, ⟨critical, mk value⟩ ∈ list := by
  simp only [Option.isSome_iff_exists, h.eq_some]
  exact ⟨fun ⟨_, hd⟩ => ⟨_, _, hd⟩, fun ⟨v, c, hd⟩ => ⟨⟨c, v⟩, hd⟩⟩

theorem Holds.isCritical (h : Holds list mk field) :
    isCritical field = true ↔ ∃ value, ⟨true, mk value⟩ ∈ list := by
  simp only [Pqcert.isCritical, Option.any_eq_true, h.eq_some]
  exact ⟨fun ⟨_, hd, hc⟩ => ⟨_, hc ▸ hd⟩, fun ⟨v, hd⟩ => ⟨⟨true, v⟩, hd, rfl⟩⟩

theorem Holds.value (h : Holds list mk field) {value : α} :
    field.map (·.value) = some value ↔ ∃ critical, ⟨critical, mk value⟩ ∈ list := by
  simp only [Option.map_eq_some_iff, h.eq_some]
  exact ⟨fun ⟨_, hd, hv⟩ => ⟨_, hv ▸ hd⟩, fun ⟨c, hd⟩ => ⟨⟨c, value⟩, hd, rfl⟩⟩

theorem Holds.forall (h : Holds list mk field) {p : Decoded α → Prop} :
    (∀ d, field = some d → p d) ↔
      ∀ critical value, ⟨critical, mk value⟩ ∈ list → p ⟨critical, value⟩ := by
  simp only [h.eq_some]
  exact ⟨fun hp c v hm => hp ⟨c, v⟩ hm, fun hp d hm => hp _ _ hm⟩

/-- An extension appears at most once. -/
theorem Holds.unique (h : Holds list mk field) {c₁ c₂ : Bool} {v₁ v₂ : α}
    (h₁ : ⟨c₁, mk v₁⟩ ∈ list) (h₂ : ⟨c₂, mk v₂⟩ ∈ list) : c₁ = c₂ ∧ v₁ = v₂ := by
  simpa using ((h _ _).mpr h₁).symm.trans ((h _ _).mpr h₂)
end

variable {P : Primitives} {c : X509} {e : Extensions}

namespace Extensions.Decodes
variable (h : Decodes c.extensions e)
include h

theorem isCa_iff : e.isCa = true ↔ c.IsCa := by
  simp only [isCa, Option.any_eq_true, h.basicConstraints.eq_some]
  constructor
  · rintro ⟨⟨critical, _, pathLen⟩, hm, rfl⟩; exact ⟨pathLen, critical, hm⟩
  · rintro ⟨pathLen, critical, hm⟩; exact ⟨⟨critical, true, pathLen⟩, hm, rfl⟩

theorem pathLen_iff {n : Nat} : e.pathLen = some n ↔ c.PathLen n := by
  simp only [pathLen, Option.bind_eq_some_iff, h.basicConstraints.eq_some]
  constructor
  · rintro ⟨⟨critical, ca, _⟩, hm, rfl⟩; exact ⟨ca, critical, hm⟩
  · rintro ⟨ca, critical, hm⟩; exact ⟨⟨critical, ca, some n⟩, hm, rfl⟩

theorem pathLen_isNone : e.pathLen.isNone = true ↔ ∀ n, ¬c.PathLen n := by
  simp [← h.pathLen_iff, Option.eq_none_iff_forall_ne_some]

theorem purposes_iff {purposes : List Oid} : e.purposes = some purposes ↔ c.Purposes purposes :=
  h.extendedKeyUsage.value

theorem subjectKeyId_iff {id : Bytes} : e.subjectKeyIdBytes = some id ↔ c.SubjectKeyId id :=
  h.subjectKeyId.value

theorem authorityKeyId_iff {id : Bytes} :
    e.authorityKeyIdBytes = some id ↔ c.AuthorityKeyIdField id := by
  simp only [authorityKeyIdBytes, Option.bind_eq_some_iff, h.authorityKeyId.eq_some]
  constructor
  · rintro ⟨aki, hm, hid⟩; exact ⟨aki.value, ⟨_, hm⟩, hid⟩
  · rintro ⟨aki, ⟨critical, hm⟩, hid⟩; exact ⟨⟨critical, aki⟩, hm, hid⟩

theorem checkKeyUsage_iff {must may : List KeyUsageBit} :
    checkKeyUsage e must may = .ok () ↔ KeyUsageIs c must may := by
  simp only [checkKeyUsage, bind_eq_ok, okOr_eq_ok, exists_unit, ensure_eq_ok, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.mem_append, h.keyUsage.eq_some]
  constructor
  · rintro ⟨⟨_, bits⟩, hm, rfl, hmust, hmay⟩; exact ⟨bits, hm, hmust, hmay⟩
  · rintro ⟨bits, hm, hmust, hmay⟩; exact ⟨⟨true, bits⟩, hm, rfl, hmust, hmay⟩

theorem requireAuthorityKeyId_iff {auth : Authentication} :
    requireAuthorityKeyId e auth = .ok () ↔ (∃ aki, c.AuthorityKeyId aki) ∨ auth = .mtcProof := by
  rw [requireAuthorityKeyId, ensure_eq_ok, Bool.or_eq_true, beq_iff_eq]
  exact or_congr_left h.authorityKeyId.isSome

theorem isMtcCa_iff : e.mtcCa.isSome = true ↔ c.IsMtcCa := h.mtcCa.isSome

theorem not_isMtcCa_iff : e.mtcCa = none ↔ ¬c.IsMtcCa := by
  simp [← h.isMtcCa_iff]

theorem claimsSelfSigned_iff : claimsSelfSigned c e = true ↔ ClaimsSelfSigned c := by
  simp only [claimsSelfSigned, ClaimsSelfSigned, ← h.authorityKeyId_iff, ← h.subjectKeyId_iff]
  cases e.authorityKeyIdBytes <;> simp [@eq_comm _ e.subjectKeyIdBytes]

end Extensions.Decodes

/-! ## Serial numbers -/

private theorem foldl_value_bounds (octets : Bytes) (n : Nat) :
    n * 256 ^ octets.length ≤ octets.foldl (fun n b => 256 * n + b.toNat) n ∧
      octets.foldl (fun n b => 256 * n + b.toNat) n < (n + 1) * 256 ^ octets.length := by
  induction octets generalizing n with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨low, high⟩ := ih (256 * n + b.toNat)
    have hb := b.toNat_lt
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    constructor
    · refine Nat.le_trans ?_ low
      rw [Nat.mul_comm (256 ^ _), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · refine Nat.lt_of_lt_of_le high ?_
      rw [Nat.mul_comm (256 ^ _), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

/-- The octet test in `check_base_fields` holds exactly for positive integers. -/
theorem serial_positive_iff (i : Integer) :
    (i.octets.head?.any (· < 0x80) && i.octets != [0]) = true ↔ 0 < integerValue i := by
  obtain ⟨octets, minimal⟩ := i
  have bounds := foldl_value_bounds octets 0
  simp only [integerValue, unsignedValue]
  match octets, minimal with
  | a :: rest, minimal =>
    by_cases ha : a < 0x80
    · have hge : ¬(a ≥ 0x80) := by simpa using ha
      simp only [List.head?_cons, Option.any_some, ha, hge, decide_true, decide_false,
        Bool.true_and, bne_iff_ne, Bool.false_eq_true, ite_false, Int.natCast_pos]
      match rest, minimal with
      | [], _ => simp [Nat.pos_iff_ne_zero, ← UInt8.toNat_inj]
      | b :: rest, minimal =>
        have low := (foldl_value_bounds rest (256 * a.toNat + b.toNat)).1
        have : 0 < 256 * a.toNat + b.toNat := by
          simp only [isMinimalInteger, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne, decide_eq_false_iff_not, ne_eq, ← UInt8.toNat_inj,
            UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at minimal
          omega
        have := Nat.mul_pos this (Nat.pow_pos (n := rest.length) (show 0 < 256 by decide))
        simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
        simp
        omega
    · have hge : a ≥ 0x80 := by simpa using ha
      have high := Int.ofNat_lt.mpr bounds.2
      rw [Nat.zero_add, Nat.one_mul, Int.natCast_pow] at high
      simp only [List.head?_cons, Option.any_some, ha, hge, decide_true, decide_false,
        Bool.false_and, Bool.false_eq_true, ite_true, false_iff]
      exact Int.not_lt.mpr (Int.le_of_lt (Int.sub_neg_of_lt high))

/-! ## Each check, in the vocabulary of the specification -/

/-- What `check_signature_fields` establishes for each result. -/
private def SignatureFields (P : Primitives) (c : X509) : Authentication → Prop
  | .signature => ¬c.IsMtcCa ∧ c.signatureAlgorithm = mlDsa87 ∧ c.signature = mlDsa87 ∧
      c.signatureValue.unusedBits = 0 ∧ c.signatureValue.bytes.length = 4627
  | .mtcProof => ¬c.IsMtcCa ∧
      (c.signature = ⟨.mtcProof, none⟩ ∧ c.signatureAlgorithm = ⟨.mtcProof, none⟩) ∧
      P.checkTrustAnchorName c.issuer = .ok () ∧ c.issuer ≠ c.subject ∧
      c.signatureValue.unusedBits = 0 ∧ P.decodeProof c.serial c.signatureValue.bytes = .ok ()
  | .unsigned => (c.signature = ⟨.unsigned, none⟩ ∧ c.signatureAlgorithm = ⟨.unsigned, none⟩ ∧
      c.signatureValue = ⟨0, []⟩) ∧ c.IsCa ∧
      (∃ value, c.Has true (.mtcCa value) ∧ value.signatureAlgorithm = mlDsa87 ∧
        2 ^ 48 ≤ value.minSerial ∧ 2 ^ 48 ≤ value.maxSerial) ∧
      P.checkTrustAnchorName c.subject = .ok ()

private theorem SignatureFields.unsigned_iff {auth : Authentication}
    (h : SignatureFields P c auth) : auth = .unsigned ↔ c.IsMtcCa := by
  cases auth
  · simpa using h.1
  · simpa using h.1
  · obtain ⟨_, _, ⟨value, hm, _⟩, _⟩ := h
    simpa using ⟨value, _, hm⟩

private theorem SignatureFields.mtcProof_iff {auth : Authentication}
    (h : SignatureFields P c auth) : auth = .mtcProof ↔ c.HasProof := by
  unfold X509.HasProof
  cases auth
  · rw [h.2.1]; decide
  · rw [h.2.1.2]; decide
  · rw [h.1.2.1]; decide

private theorem checkIdentifiers_iff {oid : Oid} (h : c.signatureAlgorithm.oid = oid) :
    checkIdentifiers c = .ok () ↔
      c.signature = ⟨oid, none⟩ ∧ c.signatureAlgorithm = ⟨oid, none⟩ := by
  subst h
  rcases halg : c.signatureAlgorithm with ⟨oid, _ | _⟩ <;>
    simp [checkIdentifiers, halg, @eq_comm _ c.signature]

theorem checkBaseFields_iff {auth : Authentication} :
    checkBaseFields P c auth = .ok () ↔
      0 < integerValue c.serial ∧ c.serial.octets.length ≤ 20 ∧ c.notBefore ≤ c.notAfter ∧
      c.issuer ≠ [] ∧
      (P.checkName c.issuer = .ok () ∨ (auth = .unsigned ∧ c.issuer = unsignedIssuer)) ∧
      P.checkName c.subject = .ok () ∧ (c.issuerUniqueId = none ∧ c.subjectUniqueId = none) := by
  have issuer : checkIssuerName P c auth = .ok () ↔
      (P.checkName c.issuer = .ok () ∨ (auth = .unsigned ∧ c.issuer = unsignedIssuer)) := by
    by_cases auth = .unsigned <;> by_cases c.issuer = unsignedIssuer <;> simp [checkIssuerName, *]
  simp only [checkBaseFields, bind_eq_ok, exists_unit, ensure_eq_ok, serial_positive_iff, issuer]
  simp

theorem checkAuthorityCertIssuer_iff {names : List GeneralName} :
    checkAuthorityCertIssuer P names = .ok () ↔ ∃ name, names = [.directoryName name] ∧
      (name = unsignedIssuer ∨ name ≠ [] ∧ P.checkName name = .ok ()) := by
  unfold checkAuthorityCertIssuer
  split
  · rename_i name
    by_cases name = unsignedIssuer <;> by_cases name = [] <;> simp [*]
  · rename_i other
    simpa using fun name heq => absurd heq (other name)

theorem checkAltName_iff {name : GeneralName} :
    checkAltName P name = .ok () ↔ ValidAltName P name := by
  cases name <;> simp [checkAltName, AltName.fromGeneralName, ValidAltName]

theorem checkAltNames_iff {names : List GeneralName} :
    checkAltNames P names = .ok () ↔ names ≠ [] ∧ ∀ name ∈ names, ValidAltName P name := by
  simp [checkAltNames, checkAltName_iff]

/-- Among well-formed extensions, only `other` can carry a constraint identifier. -/
private theorem unconstrained_iff
    (wellFormed : ∀ critical oid error, ⟨critical, .malformed oid error⟩ ∉ c.extensions) :
    Unconstrained c ↔
      ∀ critical oid, c.Has critical (.other oid) → oid ∉ UNSUPPORTED_CONSTRAINTS := by
  refine ⟨fun h _ _ hm => h _ hm, fun h ⟨critical, value⟩ hm => ?_⟩
  cases value
  case malformed => exact absurd hm (wellFormed _ _ _)
  case other => exact h _ _ hm
  all_goals simp only [Extension.oid, ExtensionValue.oid]; decide

/-- RFC 5280's table singles out the same purposes as `SIGNING_PURPOSES`. -/
private theorem consistent_keyEncipherment {p : Oid} {bits : List KeyUsageBit}
    (must : .keyEncipherment ∈ bits) (only : ∀ b ∈ bits, b = .keyEncipherment) :
    Consistent p bits ↔ p ∉ SIGNING_PURPOSES := by
  have mem (b : KeyUsageBit) : b ∈ bits ↔ b = .keyEncipherment := ⟨only b, (· ▸ must)⟩
  simp only [Consistent, mem]
  constructor
  · intro h hp
    simp only [SIGNING_PURPOSES, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa using h [.digitalSignature, .keyAgreement] (by decide)
    · simpa using h [.digitalSignature] (by decide)
    · simpa using h [.digitalSignature, .nonRepudiation] (by decide)
    · simpa using h [.digitalSignature, .nonRepudiation] (by decide)
  · intro hp allowed hrow
    simp only [consistentBits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
    rcases hrow with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact absurd (by decide) hp | simp

private theorem consistent_digitalSignature {p : Oid} {bits : List KeyUsageBit}
    (must : .digitalSignature ∈ bits) : Consistent p bits := by
  intro allowed hrow
  simp only [consistentBits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  rcases hrow with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, .head _, must⟩

namespace Extensions.Decodes
variable (h : Decodes c.extensions e)
include h

private theorem checkSignatureFields_iff {auth : Authentication} :
    checkSignatureFields P c e = .ok auth ↔ SignatureFields P c auth := by
  have bits {b : BitString} : b.unusedBits = 0 ∧ b.bytes = [] ↔ b = ⟨0, []⟩ := by
    cases b; simp
  unfold checkSignatureFields
  split
  · rename_i mtcCa hsome
    have hm := h.mtcCa.eq_some.mp hsome
    have only : (∃ value, c.Has true (.mtcCa value) ∧ value.signatureAlgorithm = mlDsa87 ∧
        2 ^ 48 ≤ value.minSerial ∧ 2 ^ 48 ≤ value.maxSerial) ↔
        mtcCa.critical = true ∧ mtcCa.value.check = .ok () := by
      simp only [MtcCa.check, bind_eq_ok, exists_unit, Algorithm.requireSignature_eq_ok,
        ensure_eq_ok, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hv, rest⟩
        obtain ⟨critical, rfl⟩ := h.mtcCa.unique hm hv
        exact ⟨critical, rest⟩
      · exact fun ⟨critical, rest⟩ => ⟨_, critical ▸ hm, rest⟩
    have isMtcCa : c.IsMtcCa := ⟨_, _, hm⟩
    split
    · rename_i halg
      simp only [bind_eq_ok, exists_unit, ensure_eq_ok, checkIdentifiers_iff (beq_iff_eq.mp halg),
        beq_iff_eq, BitString.asBytes_eq_some, bits, Bool.and_eq_true, h.isCa_iff, pure_eq_ok,
        Except.ok.injEq]
      cases auth <;> simp only [SignatureFields, only] <;> grind
    · rename_i halg
      cases auth <;> simp only [SignatureFields] <;> grind [throw_eq_error]
  · rename_i hnone
    have notMtcCa := h.not_isMtcCa_iff.mp hnone
    have unsigned : ¬SignatureFields P c .unsigned := fun hu => notMtcCa (hu.unsigned_iff.mp rfl)
    split
    · rename_i halg
      have signature : ¬SignatureFields P c .signature :=
        fun hs => by cases hs.mtcProof_iff.mpr (beq_iff_eq.mp halg)
      cases auth
      · simp [signature]
      · simp [SignatureFields, checkIdentifiers_iff (beq_iff_eq.mp halg), notMtcCa, and_assoc]
      · simp [unsigned]
    · rename_i halg
      have proof : ¬SignatureFields P c .mtcProof :=
        fun hp => halg (beq_iff_eq.mpr (hp.mtcProof_iff.mp rfl))
      cases auth
      · simp [SignatureFields, SIGNATURE_LEN, notMtcCa, and_assoc]
      · simp [proof]
      · simp [unsigned]

theorem checkCommonExtensions_iff :
    checkCommonExtensions P c e = .ok () ↔
      ((∀ oid, ¬c.Has true (.other oid)) ∧ Unconstrained c) ∧
      (∀ id, ¬c.Has true (.subjectKeyId id)) ∧
      (∀ critical aki, c.Has critical (.authorityKeyId aki) → critical = false ∧
        aki.keyIdentifier ≠ none ∧ (aki.certIssuer = none ↔ aki.certSerial = none)) ∧
      (∀ aki names, c.AuthorityKeyId aki → aki.certIssuer = some names →
        ∃ name, names = [.directoryName name] ∧
          (name = unsignedIssuer ∨ name ≠ [] ∧ P.checkName name = .ok ())) ∧
      (∀ purposes, c.Purposes purposes → purposes ≠ []) ∧
      (∀ critical oids, c.Has critical (.policies oids) →
        critical = false ∧ oids ≠ [] ∧ oids.Nodup) ∧
      (c.subject = [] → ∃ names, c.Has true (.subjectAltName names)) ∧
      (∀ names, c.AltNames names → names ≠ [] ∧ ∀ name ∈ names, ValidAltName P name) := by
  have other : (∀ ext ∈ e.other, ext.critical = false ∧ ext.oid ∉ UNSUPPORTED_CONSTRAINTS) ↔
      (∀ oid, ¬c.Has true (.other oid)) ∧ Unconstrained c := by
    rw [unconstrained_iff h.wellFormed]
    constructor
    · intro ho
      exact ⟨fun oid hm => by simpa using (ho _ ((h.other _).mpr ⟨hm, _, rfl⟩)).1,
        fun _ oid hm => (ho _ ((h.other _).mpr ⟨hm, _, rfl⟩)).2⟩
    · rintro ⟨hc, hu⟩ ⟨critical, value⟩ hm
      obtain ⟨hm, oid, rfl⟩ := (h.other _).mp hm
      exact ⟨by cases critical <;> first | rfl | exact absurd hm (hc _), hu _ _ hm⟩
  have purposes : e.purposes.all (!·.isEmpty) = true ↔ ∀ ps, c.Purposes ps → ps ≠ [] := by
    simp [← h.purposes_iff, Option.all_eq_true]
  have pair {α β : Type} (a : Option α) (b : Option β) :
      a.isSome = b.isSome ↔ (a = none ↔ b = none) := by
    cases a <;> cases b <;> simp
  rw [← other]
  simp only [checkCommonExtensions, bind_eq_ok, exists_unit, tryForEach_eq_ok, require_eq_ok,
    ensure_eq_ok, ifSome_eq_ok, h.authorityKeyId.forall, h.policies.forall,
    h.subjectAltName.forall, purposes, checkAltNames_iff, checkAuthorityCertIssuer_iff,
    Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, h.subjectKeyId.isCritical, h.authorityKeyId.isCritical,
    h.subjectAltName.isCritical, allDistinct_iff, beq_iff_eq, pair, List.isEmpty_iff,
    List.contains_eq_mem, decide_eq_true_eq, Option.isSome_iff_ne_none, not_or, not_exists]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨ski, akiCritical⟩, aki, eku, policies, subject, altNames⟩
    exact ⟨ski, fun _ _ hm => ⟨fun hc => akiCritical _ (hc ▸ hm), (aki _ _ hm).1, (aki _ _ hm).2.1⟩,
      fun _ _ ⟨_, hm⟩ => (aki _ _ hm).2.2 _, eku, policies,
      subject.resolve_left ∘ not_not_intro, fun _ ⟨_, hm⟩ => altNames _ _ hm⟩
  · rintro ⟨ski, aki, issuer, eku, policies, subject, altNames⟩
    exact ⟨⟨ski, fun _ hm => (aki _ _ hm).1 rfl⟩,
      fun _ _ hm => ⟨(aki _ _ hm).2.1, (aki _ _ hm).2.2, fun _ => issuer _ _ ⟨_, hm⟩⟩, eku,
      policies, Decidable.imp_iff_not_or.mp subject, fun _ _ hm => altNames _ ⟨_, hm⟩⟩

theorem checkCa_iff {algorithm : Algorithm} {auth : Authentication} (ca : c.IsCa) :
    checkCa c algorithm e auth = .ok () ↔
      algorithm = .mlDsa87 ∧ c.subject ≠ [] ∧
      (∃ pathLen, c.Has true (.basicConstraints ⟨true, pathLen⟩)) ∧
      (auth = .unsigned →
        KeyUsageIs c [.keyCertSign] [.cRLSign, .digitalSignature, .nonRepudiation]) ∧
      (auth ≠ .unsigned → (∃ id, c.SubjectKeyId id) ∧
        KeyUsageIs c [.keyCertSign, .cRLSign] [.digitalSignature, .nonRepudiation] ∧
        (ClaimsSelfSigned c → ∀ n, ¬c.PathLen n) ∧
        (¬ClaimsSelfSigned c → (∃ aki, c.AuthorityKeyId aki) ∨ auth = .mtcProof)) := by
  have critical : isCritical e.basicConstraints = true ↔
      ∃ pathLen, c.Has true (.basicConstraints ⟨true, pathLen⟩) := by
    obtain ⟨pathLen, _, hm⟩ := ca
    rw [h.basicConstraints.isCritical]
    exact ⟨fun ⟨_, hv⟩ => ⟨pathLen, (h.basicConstraints.unique hv hm).2 ▸ hv⟩,
      fun ⟨_, hv⟩ => ⟨_, hv⟩⟩
  have ski : e.subjectKeyId.isSome = true ↔ ∃ id, c.SubjectKeyId id := h.subjectKeyId.isSome
  simp only [checkCa, bind_eq_ok, exists_unit, ensure_eq_ok, critical, ← ski,
    ← h.checkKeyUsage_iff, ← h.claimsSelfSigned_iff, ← h.requireAuthorityKeyId_iff,
    ← h.pathLen_isNone]
  by_cases auth = .unsigned <;> cases claimsSelfSigned c e <;> simp [*]

theorem checkEndEntity_iff {algorithm : Algorithm} {auth : Authentication} :
    checkEndEntity algorithm e auth = .ok () ↔
      (∀ n, ¬c.PathLen n) ∧ ((∃ aki, c.AuthorityKeyId aki) ∨ auth = .mtcProof) ∧
      (algorithm = .mlDsa87 → KeyUsageIs c [.digitalSignature] [.nonRepudiation]) ∧
      (algorithm = .mlKem1024 → KeyUsageIs c [.keyEncipherment] []) ∧
      ∃ purposes, c.Purposes purposes ∧ .anyExtendedKeyUsage ∉ purposes ∧
        ∀ p ∈ purposes, ∀ bits, c.KeyUsage bits → Consistent p bits := by
  simp only [checkEndEntity, bind_eq_ok, exists_unit, ensure_eq_ok, okOr_eq_ok, h.pathLen_isNone,
    h.requireAuthorityKeyId_iff, h.checkKeyUsage_iff, h.purposes_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases algorithm <;>
    simp only [reduceCtorEq, false_implies, true_implies, true_and] <;>
    refine and_congr_right fun ⟨bits, hbits, must, may⟩ => exists_congr fun purposes =>
      and_congr_right fun _ => and_congr (by simp) ?_
  · refine ⟨fun _ p _ bits' ⟨_, hbits'⟩ => ?_, fun _ => by simp⟩
    exact (h.keyUsage.unique hbits hbits').2 ▸ consistent_digitalSignature (must _ (.head _))
  · have consistent {p : Oid} : Consistent p bits ↔ p ∉ SIGNING_PURPOSES :=
      consistent_keyEncipherment (must _ (.head _)) (by simpa using may)
    simp only [reduceCtorEq, beq_iff_eq, Bool.or_eq_true, false_or, Bool.not_eq_true',
      List.any_eq_false, List.contains_eq_mem, decide_eq_true_eq, ← consistent]
    exact ⟨fun hp p hm _ ⟨_, hbits'⟩ => (h.keyUsage.unique hbits hbits').2 ▸ hp p hm,
      fun hp p hm => hp p hm bits ⟨_, hbits⟩⟩

theorem checkProfile_hasProof {algorithm : Algorithm} {hasProof : Bool}
    (ok : checkProfile P c algorithm e = .ok hasProof) : hasProof = true ↔ c.HasProof := by
  simp only [checkProfile, bind_eq_ok, exists_unit, h.checkSignatureFields_iff, pure_eq_ok,
    Except.ok.injEq] at ok
  obtain ⟨_, _, fields, _, _, _, rfl⟩ := ok
  rw [beq_iff_eq, fields.mtcProof_iff]

theorem checkProfile_iff {key : PublicKey} (spki : c.publicKey = key.toSpki)
    (hkey : P.checkKey key.algorithm key.bytes = .ok ()) :
    (∃ hasProof, checkProfile P c key.algorithm e = .ok hasProof) ↔
      Conforms P c ∧ Rfc5280Fields P c ∧ LocalRules P c := by
  have dsa : c.publicKey.algorithm = mlDsa87 ↔ key.algorithm = .mlDsa87 := by
    simp [spki, PublicKey.toSpki]
  have kem : c.publicKey.algorithm = mlKem1024 ↔ key.algorithm = .mlKem1024 := by
    simp [spki, PublicKey.toSpki]
  have caIff {auth} (ca : c.IsCa) :=
    (iff_of_eq (congrArg (· = .ok ()) (ite_eq_left (h.isCa_iff.mpr ca) :
      checkRole c key.algorithm e auth = _))).trans (h.checkCa_iff ca)
  have eeIff {auth} (ee : ¬c.IsCa) :=
    (iff_of_eq (congrArg (· = .ok ()) (ite_eq_right (mt h.isCa_iff.mp ee) :
      checkRole c key.algorithm e auth = _))).trans h.checkEndEntity_iff
  simp only [checkProfile, bind_eq_ok, exists_unit, ensure_eq_ok, beq_iff_eq, checkBaseFields_iff,
    h.checkSignatureFields_iff, h.checkCommonExtensions_iff, pure_eq_ok, Except.ok.injEq]
  constructor
  · rintro ⟨_, version, auth, fields, ⟨positive, short, validity, issuer, name₁, name₂, uniqueIds⟩,
      ⟨⟨recognized, unconstrained⟩, ski, aki, akiIssuer, purposes, policies, emptySubject,
      altNames⟩, role, _⟩
    have asserted : PoliciesAreAsserted c :=
      fun _ _ hm => ⟨(policies _ _ hm).1, (policies _ _ hm).2.1⟩
    have caRole (ca : c.IsCa) := (caIff ca).mp role
    have eeRole (ee : ¬c.IsCa) := (eeIff ee).mp role
    have algorithm : c.publicKey.algorithm = mlDsa87 ∨ c.publicKey.algorithm = mlKem1024 := by
      rw [dsa, kem]; cases key.algorithm <;> simp
    have caUsage (signed : auth ≠ .unsigned) (ca : c.IsCa) : CaUsage c :=
      ⟨((caRole ca).2.2.2.2 signed).2.1, (caRole ca).2.2.1, asserted⟩
    have eeUsage (ee : ¬c.IsCa) : EndEntityUsage c :=
      have ⟨_, _, signing, establishment, eku⟩ := eeRole ee
      ⟨signing ∘ dsa.mp, establishment ∘ kem.mp, eku, asserted⟩
    refine ⟨?_, ⟨⟨positive, short⟩, issuer, fun ca => (caRole ca).2.1, emptySubject, uniqueIds,
        recognized, aki, ski,
        fun ca notMtcCa => ((caRole ca).2.2.2.2 (mt fields.unsigned_iff.mp notMtcCa)).1,
        fun _ ⟨_, hm⟩ => (policies _ _ hm).2, altNames,
        fun n hn => Classical.byContradiction fun ee => (eeRole ee).1 n hn, purposes⟩,
      ⟨fun _ _ ⟨_, hm⟩ => h.wellFormed _ _ _ hm, validity,
        name₁.imp_right (.imp_left fields.unsigned_iff.mp), name₂, akiIssuer,
        by rw [spki]; rfl, fun ha => ?_, fun ha => ?_,
        fun _ hm => by simpa using (policies _ _ hm).1, unconstrained⟩⟩
    · cases auth
      · obtain ⟨notMtcCa, sigAlg, sig, sigValue⟩ := fields
        refine .cnsa2 notMtcCa ⟨h.nodup, ⟨sig, sigAlg, sigValue, version, algorithm⟩,
          fun ca => dsa.mpr (caRole ca).1, fun ca self => ?_,
          fun ca other => ⟨caUsage nofun ca,
            (((caRole ca).2.2.2.2 nofun).2.2.2 other).resolve_right nofun⟩,
          fun ee => ⟨eeUsage ee, (eeRole ee).2.1.resolve_right nofun⟩⟩
        obtain ⟨_, _, ⟨pathLen, bc⟩, _, rest⟩ := caRole ca
        obtain ⟨hski, ku, noPathLen, _⟩ := rest nofun
        cases pathLen
        · exact ⟨hski, ku, bc⟩
        · exact absurd ⟨_, _, bc⟩ (noPathLen self _)
      · obtain ⟨notMtcCa, algs, name, different, proof⟩ := fields
        exact .mtcCertificate ⟨h.nodup, version, notMtcCa, algs, proof, name, different, algorithm,
          fun ca => dsa.mpr (caRole ca).1, caUsage nofun, eeUsage⟩
      · obtain ⟨unsigned, ca, parameters, name⟩ := fields
        obtain ⟨alg, _, bc, ku, _⟩ := caRole ca
        exact .mtcAuthority ⟨h.nodup, version, unsigned, parameters, name, dsa.mpr alg, bc, ku rfl⟩
    · rw [spki, ← dsa.mp ha]; exact hkey
    · rw [spki, ← kem.mp ha]; exact hkey
  · rintro ⟨conforms, rfc, own⟩
    suffices ∃ auth, c.version = 2 ∧ SignatureFields P c auth ∧
        checkRole c key.algorithm e auth = .ok () by
      obtain ⟨auth, version, fields, role⟩ := this
      refine ⟨_, version, auth, fields, ⟨rfc.serial.1, rfc.serial.2, own.validity, rfc.issuer,
        own.issuerName.imp_right (.imp_left fields.unsigned_iff.mpr), own.subjectName,
        rfc.uniqueIds⟩, ⟨⟨rfc.recognized, own.unconstrained⟩, rfc.subjectKeyId,
        rfc.authorityKeyId, own.authorityCertIssuer, rfc.purposes,
        fun critical oids hm => ⟨?_, rfc.policies _ ⟨_, hm⟩⟩, rfc.emptySubject, rfc.altNames⟩,
        role, rfl⟩
      cases critical <;> first | rfl | exact absurd hm (own.policies _)
    have eeRole {auth} (ee : ¬c.IsCa) (usage : EndEntityUsage c) (aki) :
        checkRole c key.algorithm e auth = .ok () :=
      (eeIff ee).mpr ⟨fun n hn => ee (rfc.pathLen n hn), aki, usage.signatureKeyUsage ∘ dsa.mpr,
        usage.establishmentKeyUsage ∘ kem.mpr, usage.purposes⟩
    cases conforms with
    | cnsa2 notMtcCa cnsa =>
      refine ⟨.signature, cnsa.base.version, ⟨notMtcCa, cnsa.base.signatureAlgorithm,
        cnsa.base.signature, cnsa.base.signatureValue⟩, ?_⟩
      by_cases ca : c.IsCa
      · refine (caIff ca).mpr ?_
        by_cases self : ClaimsSelfSigned c
        · have role := cnsa.selfSignedCa ca self
          refine ⟨dsa.mp (cnsa.caKey ca), rfc.caSubject ca, ⟨_, role.basicConstraints⟩, nofun,
            fun _ => ⟨role.subjectKeyId, role.keyUsage, fun _ n ⟨_, _, hm⟩ => ?_, (absurd self ·)⟩⟩
          cases (h.basicConstraints.unique hm role.basicConstraints).2
        · have role := cnsa.nonSelfSignedCa ca self
          exact ⟨dsa.mp (cnsa.caKey ca), rfc.caSubject ca, role.basicConstraints, nofun,
            fun _ => ⟨rfc.caSubjectKeyId ca notMtcCa, role.keyUsage, (absurd · self),
              fun _ => .inl role.authorityKeyId⟩⟩
      · exact eeRole ca (cnsa.endEntity ca).1 (.inl (cnsa.endEntity ca).authorityKeyId)
    | mtcCertificate mtc =>
      refine ⟨.mtcProof, mtc.version,
        ⟨mtc.notMtcCa, mtc.algorithm, mtc.issuer, mtc.notSelfIssued, mtc.proof⟩, ?_⟩
      by_cases ca : c.IsCa
      · exact (caIff ca).mpr ⟨dsa.mp (mtc.caKey ca), rfc.caSubject ca,
          (mtc.ca ca).basicConstraints, nofun, fun _ => ⟨rfc.caSubjectKeyId ca mtc.notMtcCa,
            (mtc.ca ca).keyUsage, fun self => absurd self.1 mtc.notSelfIssued, fun _ => .inr rfl⟩⟩
      · exact eeRole ca (mtc.endEntity ca) (.inr rfl)
    | mtcAuthority mtc =>
      have ca : c.IsCa := mtc.basicConstraints.imp fun _ hm => ⟨_, hm⟩
      exact ⟨.unsigned, mtc.version, ⟨mtc.unsigned, ca, mtc.parameters, mtc.subject⟩,
        (caIff ca).mpr ⟨dsa.mp mtc.publicKey, rfc.caSubject ca, mtc.basicConstraints,
          fun _ => mtc.keyUsage, (absurd rfl ·)⟩⟩

end Extensions.Decodes

/-! ## Headline theorems -/

theorem Certificate.fromX509_eq_ok {cert : Certificate} :
    Certificate.fromX509 P c = .ok cert ↔
      cert.inner = c ∧ PublicKey.fromSpki P c.publicKey = .ok cert.publicKey ∧
        decode c.extensions = .ok cert.extensions ∧
        checkProfile P c cert.publicKey.algorithm cert.extensions = .ok cert.hasMtcProof := by
  simp only [fromX509, bind_eq_ok, pure_eq_ok, Except.ok.injEq]
  constructor
  · rintro ⟨_, hk, _, he, _, hp, rfl⟩; exact ⟨rfl, hk, he, hp⟩
  · rintro ⟨rfl, hk, he, hp⟩; exact ⟨_, hk, _, he, _, hp, rfl⟩

/-- **The parser accepts exactly** the certificates that satisfy the CNSA 2.0 profile or
one of the two Merkle tree profiles, the listed RFC 5280 rules, and the listed local rules. -/
theorem Certificate.fromX509_isOk_iff :
    (∃ cert, Certificate.fromX509 P c = .ok cert) ↔
      Conforms P c ∧ Rfc5280Fields P c ∧ LocalRules P c := by
  constructor
  · rintro ⟨cert, h⟩
    obtain ⟨_, hk, he, hp⟩ := fromX509_eq_ok.mp h
    obtain ⟨spki, hkey⟩ := PublicKey.fromSpki_eq_ok.mp hk
    exact ((decode_decodes he).checkProfile_iff spki hkey).mp ⟨_, hp⟩
  · rintro ⟨conforms, rfc, own⟩
    have ⟨nodup, algorithm⟩ : (c.extensions.map (·.oid)).Nodup ∧
        (c.publicKey.algorithm = mlDsa87 ∨ c.publicKey.algorithm = mlKem1024) := by
      cases conforms with
      | cnsa2 _ p => exact ⟨p.noDuplicates, p.base.publicKey⟩
      | mtcCertificate p => exact ⟨p.noDuplicates, p.publicKey⟩
      | mtcAuthority p => exact ⟨p.noDuplicates, .inl p.publicKey⟩
    obtain ⟨e, he⟩ := decode_isOk nodup fun _ _ _ hm => own.wellFormed _ _ ⟨_, hm⟩
    have ⟨key, spki, hkey⟩ : ∃ key : PublicKey,
        c.publicKey = key.toSpki ∧ P.checkKey key.algorithm key.bytes = .ok () := by
      have whole := own.wholeKey
      rcases algorithm with ha | ha
      · refine ⟨⟨.mlDsa87, _⟩, ?_, own.signatureKey ha⟩
        show _ = (⟨mlDsa87, 0, _⟩ : SubjectPublicKeyInfo)
        rw [← ha, ← whole]
      · refine ⟨⟨.mlKem1024, _⟩, ?_, own.establishmentKey ha⟩
        show _ = (⟨mlKem1024, 0, _⟩ : SubjectPublicKeyInfo)
        rw [← ha, ← whole]
    obtain ⟨hasProof, hp⟩ := ((decode_decodes he).checkProfile_iff spki hkey).mpr
      ⟨conforms, rfc, own⟩
    exact ⟨⟨c, key, e, hasProof⟩,
      fromX509_eq_ok.mpr ⟨rfl, PublicKey.fromSpki_eq_ok.mpr ⟨spki, hkey⟩, he, hp⟩⟩

theorem Certificate.parsed_of_fromX509 {cert : Certificate}
    (h : Certificate.fromX509 P c = .ok cert) : cert.Parsed P := by
  rwa [Parsed, (fromX509_eq_ok.mp h).1]

namespace Certificate.Parsed
variable {cert : Certificate} (h : cert.Parsed P)
include h

theorem conforms : Conforms P cert.inner := (fromX509_isOk_iff.mp ⟨_, h⟩).1

theorem rfc5280 : Rfc5280Fields P cert.inner := (fromX509_isOk_iff.mp ⟨_, h⟩).2.1

theorem localRules : LocalRules P cert.inner := (fromX509_isOk_iff.mp ⟨_, h⟩).2.2

theorem decodes : Decodes cert.inner.extensions cert.extensions :=
  decode_decodes (fromX509_eq_ok.mp h).2.2.1

theorem spki : cert.inner.publicKey = cert.publicKey.toSpki :=
  (PublicKey.fromSpki_eq_ok.mp (fromX509_eq_ok.mp h).2.1).1

theorem hasMtcProof_iff : cert.hasMtcProof = true ↔ cert.inner.HasProof :=
  h.decodes.checkProfile_hasProof (fromX509_eq_ok.mp h).2.2.2

/-- `is_cnsa2` is true exactly for conventional certificates. -/
theorem isCnsa2_iff : cert.isCnsa2 = true ↔ cert.inner.Conventional := by
  simp [isCnsa2, X509.Conventional, ← h.hasMtcProof_iff, ← h.decodes.not_isMtcCa_iff, and_comm]

/-- **Every conventional `Certificate` satisfies the MUST rules** of sections 6 and 7. -/
theorem cnsa2 (conventional : cert.inner.Conventional) :
    Cnsa2 (ClaimsSelfSigned cert.inner) cert.inner := by
  cases h.conforms with
  | cnsa2 _ p => exact p
  | mtcCertificate p => exact absurd (congrArg AlgorithmIdentifier.oid p.algorithm.2) conventional.2
  | mtcAuthority p => exact absurd (p.parameters.imp fun _ hm => ⟨_, hm.1⟩) conventional.1

theorem mtcAuthority (isMtcCa : cert.inner.IsMtcCa) : MtcAuthority P cert.inner := by
  cases h.conforms with
  | cnsa2 notMtcCa _ => exact absurd isMtcCa notMtcCa
  | mtcCertificate p => exact absurd isMtcCa p.notMtcCa
  | mtcAuthority p => exact p

theorem version : cert.inner.version = 2 := by
  cases h.conforms with
  | cnsa2 _ p => exact p.base.version
  | mtcCertificate p => exact p.version
  | mtcAuthority p => exact p.version

/-- Justifies the comment in `check_may_certify`. -/
theorem keyCertSign (ca : cert.inner.IsCa) {bits : List KeyUsageBit}
    (hbits : cert.inner.KeyUsage bits) : .keyCertSign ∈ bits := by
  have ⟨_, _, _, hm, must, _⟩ : ∃ must may, KeyUsageIs cert.inner (.keyCertSign :: must) may := by
    cases h.conforms with
    | cnsa2 _ p =>
      exact ⟨_, _, (Classical.em _).elim (fun self => (p.selfSignedCa ca self).keyUsage)
        fun other => (p.nonSelfSignedCa ca other).keyUsage⟩
    | mtcCertificate p => exact ⟨_, _, (p.ca ca).keyUsage⟩
    | mtcAuthority p => exact ⟨_, _, p.keyUsage⟩
  obtain ⟨_, hbits⟩ := hbits
  exact (h.decodes.keyUsage.unique hm hbits).2 ▸ must _ (.head _)

end Certificate.Parsed

end Pqcert
