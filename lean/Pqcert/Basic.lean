/-!
# Shared definitions

Byte strings, object identifiers, the error type, and lemmas about `Result`.
-/

namespace Pqcert

/-- Models `&[u8]` and `Vec<u8>`. -/
abbrev Bytes := List UInt8

/-- An object identifier, as its list of arcs. -/
abbrev Oid := List Nat

/-- Models `Error` (`src/error.rs`). Static messages are kept, because they name the
rule that failed. Formatted messages are dropped. `Rng` and `Io` are omitted. -/
inductive Error where
  | der
  | encoding
  | unsupportedAlgorithm (oid : Oid)
  | key (reason : String)
  | name
  | profile (rule : String)
  | unsupportedExtension (oid : Oid)
  | badSignature
  | path (reason : String)
  | validity (notBefore notAfter : Nat)
  | lifetime
  | pathLen
  | mtc (reason : String)
  | signing
  deriving DecidableEq, Repr

/-- Models `Result<T>`. -/
abbrev Result (α : Type) := Except Error α

/-- Models `if !condition { return Err(error) }`. -/
def require (condition : Bool) (error : Error) : Result Unit :=
  if condition then .ok () else .error error

/-- Models `ensure`. -/
def ensure (condition : Bool) (rule : String) : Result Unit :=
  require condition (.profile rule)

/-- Models `Option::ok_or`. -/
def okOr {α : Type} (x : Option α) (error : Error) : Result α :=
  match x with
  | some a => .ok a
  | none => .error error

/-- Models `iter().try_for_each(f)`. -/
def tryForEach {α : Type} (f : α → Result Unit) : List α → Result Unit
  | [] => .ok ()
  | a :: rest => f a >>= fun _ => tryForEach f rest

/-- Models `iter().map(f).collect::<Result<Vec<_>>>()`. -/
def collect {α β : Type} (f : α → Result β) : List α → Result (List β)
  | [] => .ok []
  | a :: rest => f a >>= fun b => collect f rest >>= fun bs => .ok (b :: bs)

@[simp] theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem exists_unit {p : Unit → Prop} : (∃ u, p u) ↔ p () :=
  ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

@[simp] theorem ok_bind {α β : Type} (a : α) (f : α → Result β) :
    ((.ok a : Result α) >>= f) = f a := rfl

@[simp] theorem error_bind {α β : Type} (e : Error) (f : α → Result β) :
    ((.error e : Result α) >>= f) = .error e := rfl

@[simp] theorem pure_eq_ok {α : Type} (a : α) : (pure a : Result α) = .ok a := rfl

@[simp] theorem throw_eq_error {α : Type} (e : Error) : (throw e : Result α) = .error e := rfl

@[simp] theorem require_eq_ok {c : Bool} {e : Error} {u : Unit} :
    require c e = .ok u ↔ c = true := by
  cases c <;> simp [require]

@[simp] theorem ensure_eq_ok {c : Bool} {rule : String} {u : Unit} :
    ensure c rule = .ok u ↔ c = true := require_eq_ok

@[simp] theorem okOr_eq_ok {α : Type} {x : Option α} {e : Error} {a : α} :
    okOr x e = .ok a ↔ x = some a := by
  cases x <;> simp [okOr]

@[simp] theorem tryForEach_eq_ok {α : Type} {f : α → Result Unit} {l : List α} :
    tryForEach f l = .ok () ↔ ∀ a ∈ l, f a = .ok () := by
  induction l <;> simp [tryForEach, *]

/-- If `f` can only return `g a`, then collecting succeeds when every call does. -/
theorem collect_eq_ok {α β : Type} {f : α → Result β} {g : α → β}
    (hg : ∀ a b, f a = .ok b → b = g a) {l : List α} {bs : List β} :
    collect f l = .ok bs ↔ (∀ a ∈ l, f a = .ok (g a)) ∧ bs = l.map g := by
  induction l generalizing bs with
  | nil => simp [collect, eq_comm]
  | cons a rest ih =>
    simp only [collect, bind_eq_ok, ih, Except.ok.injEq, List.mem_cons, forall_eq_or_imp,
      List.map_cons]
    constructor
    · rintro ⟨b, hb, _, ⟨hrest, rfl⟩, rfl⟩
      cases hg a b hb
      exact ⟨⟨hb, hrest⟩, rfl⟩
    · rintro ⟨⟨ha, hrest⟩, rfl⟩
      exact ⟨_, ha, _, ⟨hrest, rfl⟩, rfl⟩

end Pqcert
