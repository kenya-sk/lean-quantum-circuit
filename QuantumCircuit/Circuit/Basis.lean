import QuantumCircuit.Basic

/-!
# Computational-basis equivalences

This module records the two basis identifications used by circuit semantics.
`basisFinEquiv` uses mathlib's canonical `Fintype.equivFin` enumeration.  Gate
semantics instead use `basisTargetEquiv`, which separates a chosen target bit
from all remaining wires while preserving the convention `false ↔ 0` and
`true ↔ 1`.
-/

namespace QuantumCircuit

/-- An enumeration of `n`-qubit computational basis states by `Fin (2 ^ n)`.

The enumeration is the one selected by `Fintype.equivFin`; clients must not
assume a particular endian convention.  The gate-level bit convention remains
the explicit equivalence `boolFinEquiv`.
-/
noncomputable def basisFinEquiv (n : ℕ) : Basis n ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Basis n)).trans (finCongr (by simp [Basis]))

/-- Assignments of all wires other than `target`. -/
abbrev TargetRest (n : ℕ) (target : Fin n) :=
  {wire : Fin n // wire ≠ target} → Bool

/-- Split a basis state into its selected target bit and all other bits.

The first component uses `false ↔ 0`, `true ↔ 1`; the second component is
indexed by wires carrying a proof that they differ from `target`.
-/
def basisTargetEquiv {n : ℕ} (target : Fin n) :
    Basis n ≃ Fin 2 × TargetRest n target where
  toFun x := (boolFinEquiv (x target), fun wire => x wire.1)
  invFun p wire :=
    if h : wire = target then boolFinEquiv.symm p.1 else p.2 ⟨wire, h⟩
  left_inv x := by
    funext wire
    by_cases h : wire = target
    · subst wire
      simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨bit, rest⟩
    apply Prod.ext
    · simp
    · funext wire
      simp [wire.2]

/-- The separated target coordinate of a computational basis state. -/
@[simp]
theorem basisTargetEquiv_fst {n : ℕ} (target : Fin n) (x : Basis n) :
    (basisTargetEquiv target x).1 = boolFinEquiv (x target) :=
  rfl

/-- The separated non-target assignment agrees with the original state. -/
@[simp]
theorem basisTargetEquiv_snd_apply {n : ℕ} (target : Fin n)
    (x : Basis n) (wire : {wire : Fin n // wire ≠ target}) :
    (basisTargetEquiv target x).2 wire = x wire.1 :=
  rfl

/-- The standard computational-basis ket indexed by `x`. -/
def ket {n : ℕ} (x : Basis n) : Basis n → ℂ :=
  Pi.single x 1

/-- Two matrices are equal when they act equally on every computational-basis ket. -/
theorem matrix_eq_of_basis_action_eq {n : ℕ}
    (A B : Matrix (Basis n) (Basis n) ℂ)
    (h : ∀ x, Matrix.mulVec A (ket x) = Matrix.mulVec B (ket x)) :
    A = B := by
  apply Matrix.ext_of_mulVec_single
  simpa [ket] using h

end QuantumCircuit
