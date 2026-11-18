import Pqcert.Model.Key
import Pqcert.Spec.Path

/-!
# Lemmas about keys and envelopes
-/

namespace Pqcert

theorem Algorithm.fromIdentifier_eq_ok {id : AlgorithmIdentifier} {a : Algorithm} :
    Algorithm.fromIdentifier id = .ok a ↔ id = a.identifier := by
  obtain ⟨oid, parameters⟩ := id
  have distinct : Oid.mlDsa87 ≠ Oid.mlKem1024 := by decide
  simp only [fromIdentifier, bind_eq_ok, okOr_eq_ok, exists_unit, ensure_eq_ok, pure_eq_ok,
    Except.ok.injEq, List.find?, identifier]
  by_cases h₁ : Oid.mlDsa87 = oid
  · subst h₁
    cases a <;> simp [distinct]
  · by_cases h₂ : Oid.mlKem1024 = oid
    · subst h₂
      cases a <;> simp [beq_false_of_ne distinct, distinct.symm]
    · cases a <;> simp [beq_false_of_ne h₁, beq_false_of_ne h₂, Ne.symm h₁, Ne.symm h₂]

@[simp] theorem Algorithm.identifier_eq_mlDsa87 {a : Algorithm} :
    a.identifier = Spec.mlDsa87 ↔ a = .mlDsa87 := by
  cases a <;> decide

@[simp] theorem Algorithm.identifier_eq_mlKem1024 {a : Algorithm} :
    a.identifier = Spec.mlKem1024 ↔ a = .mlKem1024 := by
  cases a <;> decide

@[simp] theorem Algorithm.requireSignature_eq_ok {id : AlgorithmIdentifier} :
    Algorithm.requireSignature id = .ok () ↔ id = Spec.mlDsa87 := by
  simp only [requireSignature, bind_eq_ok, fromIdentifier_eq_ok, ensure_eq_ok, beq_iff_eq]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

@[simp] theorem BitString.asBytes_eq_some {b : BitString} {bytes : Bytes} :
    b.asBytes = some bytes ↔ b.unusedBits = 0 ∧ b.bytes = bytes := by
  simp [asBytes]

variable {P : Primitives}

theorem PublicKey.fromSpki_eq_ok {spki : SubjectPublicKeyInfo} {key : PublicKey} :
    PublicKey.fromSpki P spki = .ok key ↔
      spki = key.toSpki ∧ P.checkKey key.algorithm key.bytes = .ok () := by
  obtain ⟨algorithm, unusedBits, bytes⟩ := spki
  simp only [fromSpki, bind_eq_ok, Algorithm.fromIdentifier_eq_ok, okOr_eq_ok,
    BitString.asBytes_eq_some, exists_unit, pure_eq_ok, Except.ok.injEq, toSpki]
  constructor
  · rintro ⟨_, rfl, _, ⟨rfl, rfl⟩, h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨h, hkey⟩; cases h; exact ⟨_, rfl, _, ⟨rfl, rfl⟩, hkey, rfl⟩

@[simp] theorem PublicKey.verify_eq_ok {key : PublicKey} {message signature : Bytes} :
    key.verify P message signature = .ok () ↔
      key.algorithm = .mlDsa87 ∧ P.verify key.bytes message signature = true := by
  simp [verify]

/-- A released signature verifies. This needs no assumption about the primitive,
because `sign` checks it. -/
theorem PrivateKey.sign_eq_ok {key : PrivateKey} {message signature : Bytes} :
    key.sign P message = .ok signature ↔
      key.publicKey.algorithm = .mlDsa87 ∧ P.sign key.seed message = some signature ∧
        P.verify key.publicKey.bytes message signature = true := by
  have toBool (r : Result Unit) : r.toBool = true ↔ r = .ok () := by
    cases r <;> simp [Except.toBool]
  simp only [sign, exists_unit, require_eq_ok, beq_iff_eq, bind_eq_ok, okOr_eq_ok, toBool,
    PublicKey.verify_eq_ok, pure_eq_ok, Except.ok.injEq]
  constructor
  · rintro ⟨h, _, hs, ⟨_, hv⟩, rfl⟩; exact ⟨h, hs, hv⟩
  · rintro ⟨h, hs, hv⟩; exact ⟨h, _, hs, ⟨h, hv⟩, rfl⟩

theorem verifyEnvelope_eq_ok {message : Bytes} {algorithm : AlgorithmIdentifier}
    {signature : BitString} {key : PublicKey} :
    verifyEnvelope P message algorithm signature key = .ok () ↔
      algorithm = Spec.mlDsa87 ∧ signature.unusedBits = 0 ∧ key.algorithm = .mlDsa87 ∧
        P.verify key.bytes message signature.bytes = true := by
  simp [verifyEnvelope, and_assoc]

end Pqcert
