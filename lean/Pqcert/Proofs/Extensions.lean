import Pqcert.Model.Extensions
import Pqcert.Spec.Profile

/-!
# What `Extensions::decode` returns

`Extensions.Decodes` relates the decoded struct, which the model reads, to the raw
extension list, which the specifications read.
-/

namespace Pqcert

theorem allDistinctFrom_iff {α : Type} [DecidableEq α] {seen oids : List α} :
    allDistinctFrom seen oids = true ↔ oids.Nodup ∧ ∀ oid ∈ oids, oid ∉ seen := by
  induction oids generalizing seen with
  | nil => simp [allDistinctFrom]
  | cons oid rest ih =>
    simp only [allDistinctFrom, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, ih, List.mem_cons, not_or, List.nodup_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h, hn, hr⟩
      exact ⟨⟨fun hm => (hr _ hm).1 rfl, hn⟩, h, fun o ho => (hr o ho).2⟩
    · rintro ⟨⟨hm, hn⟩, h, hr⟩
      exact ⟨h, hn, fun o ho => ⟨fun heq => hm (heq ▸ ho), hr o ho⟩⟩

@[simp] theorem allDistinct_iff {α : Type} [DecidableEq α] {oids : List α} :
    allDistinct oids = true ↔ oids.Nodup := by
  simp [allDistinct, allDistinctFrom_iff]

/-- `field` holds exactly the extension in `list` that was built with `mk`. -/
def Holds {α : Type} (list : List Extension) (mk : α → ExtensionValue)
    (field : Option (Decoded α)) : Prop :=
  ∀ critical value, field = some ⟨critical, value⟩ ↔ ⟨critical, mk value⟩ ∈ list

namespace Extensions

/-- How a decoded struct relates to the list it came from. -/
structure Decodes (list : List Extension) (e : Extensions) : Prop where
  nodup : (list.map (·.oid)).Nodup
  wellFormed : ∀ critical oid error, ⟨critical, .malformed oid error⟩ ∉ list
  basicConstraints : Holds list .basicConstraints e.basicConstraints
  keyUsage : Holds list .keyUsage e.keyUsage
  extendedKeyUsage : Holds list .extendedKeyUsage e.extendedKeyUsage
  subjectAltName : Holds list .subjectAltName e.subjectAltName
  subjectKeyId : Holds list .subjectKeyId e.subjectKeyId
  authorityKeyId : Holds list .authorityKeyId e.authorityKeyId
  policies : Holds list .policies e.policies
  mtcCa : Holds list .mtcCa e.mtcCa
  other : ∀ ext, ext ∈ e.other ↔ ext ∈ list ∧ ∃ oid, ext.value = .other oid

/-- Appending an extension with a fresh identifier overwrites nothing. -/
private theorem holds_set {α : Type} {list : List Extension} {mk : α → ExtensionValue}
    (injective : ∀ a b, mk a = mk b → a = b) (sameOid : ∀ a b, (mk a).oid = (mk b).oid)
    {critical : Bool} {value : α} (fresh : (mk value).oid ∉ list.map (·.oid)) :
    Holds (list ++ [⟨critical, mk value⟩]) mk (some ⟨critical, value⟩) := by
  intro c v
  simp only [Option.some.injEq, Decoded.mk.injEq, List.mem_append, List.mem_singleton,
    Extension.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact absurd (List.mem_map.mpr ⟨_, h, sameOid _ _⟩) fresh
    · exact ⟨rfl, (injective _ _ h).symm⟩

private theorem holds_keep {α : Type} {list : List Extension} {mk : α → ExtensionValue}
    {field : Option (Decoded α)} (h : Holds list mk field) {ext : Extension}
    (different : ∀ v, mk v ≠ ext.value) : Holds (list ++ [ext]) mk field := by
  intro c v
  rw [h c v, List.mem_append, List.mem_singleton]
  exact ⟨.inl, fun h => h.elim id fun heq => absurd (congrArg Extension.value heq) (different v)⟩

private theorem decodes_insert {list : List Extension} {out out' : Extensions} {ext : Extension}
    (h : Decodes list out) (fresh : ext.oid ∉ list.map (·.oid))
    (hinsert : out.insert ext = .ok out') : Decodes (list ++ [ext]) out' := by
  have nodup : ((list ++ [ext]).map (·.oid)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb heq => fresh ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    exact hb ▸ heq ▸ ha
  obtain ⟨critical, value⟩ := ext
  cases value <;> cases hinsert <;>
    refine ⟨nodup, by simpa using h.wellFormed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact holds_set (fun _ _ h => by cases h; rfl) (fun _ _ => rfl) fresh
      | exact holds_keep h.basicConstraints nofun
      | exact holds_keep h.keyUsage nofun
      | exact holds_keep h.extendedKeyUsage nofun
      | exact holds_keep h.subjectAltName nofun
      | exact holds_keep h.subjectKeyId nofun
      | exact holds_keep h.authorityKeyId nofun
      | exact holds_keep h.policies nofun
      | exact holds_keep h.mtcCa nofun
      | (intro ext; simp only [List.mem_append, List.mem_singleton, h.other]; grind)

private theorem decodes_insertAll {done rest : List Extension} {out out' : Extensions}
    (h : Decodes done out) (nodup : ((done ++ rest).map (·.oid)).Nodup)
    (hall : insertAll out rest = .ok out') : Decodes (done ++ rest) out' := by
  induction rest generalizing done out with
  | nil => cases hall; simpa using h
  | cons ext rest ih =>
    obtain ⟨next, hnext, hall⟩ := bind_eq_ok.mp hall
    have fresh : ext.oid ∉ done.map (·.oid) := by
      rw [List.map_append, List.nodup_append] at nodup
      exact fun hm => nodup.2.2 _ hm _ (by simp) rfl
    simpa using ih (decodes_insert h fresh hnext) (by simpa using nodup) hall

private theorem insertAll_isOk {list : List Extension}
    (wellFormed : ∀ critical oid error, ⟨critical, .malformed oid error⟩ ∉ list)
    (out : Extensions) : ∃ out', insertAll out list = .ok out' := by
  induction list generalizing out with
  | nil => exact ⟨_, rfl⟩
  | cons ext rest ih =>
    have ih := ih fun c o e hm => wellFormed c o e (.tail _ hm)
    obtain ⟨critical, value⟩ := ext
    cases value <;> first | exact ih _ | exact absurd (.head _) (wellFormed _ _ _)

theorem decode_decodes {list : List Extension} {e : Extensions} (h : decode list = .ok e) :
    Decodes list e := by
  simp only [decode, bind_eq_ok, exists_unit, ensure_eq_ok, allDistinct_iff] at h
  have empty : Decodes [] {} := by constructor <;> simp [Holds]
  simpa using decodes_insertAll empty (by simpa using h.1) h.2

theorem decode_isOk {list : List Extension} (nodup : (list.map (·.oid)).Nodup)
    (wellFormed : ∀ critical oid error, ⟨critical, .malformed oid error⟩ ∉ list) :
    ∃ e, decode list = .ok e := by
  simpa [decode, nodup] using insertAll_isOk wellFormed {}

end Extensions
end Pqcert
