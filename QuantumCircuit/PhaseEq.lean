import QuantumCircuit.Basic

/-!
# Equality up to global phase

This module defines projective equality of unitary matrices and the exact
global-phase unitary on an `n`-qubit computational basis.
-/

namespace QuantumCircuit

/-- Two unitary matrices are phase-equivalent when the first is a unit-circle
scalar multiple of the second. -/
def PhaseEq {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : UMat ι) : Prop :=
  ∃ z : Circle,
    (A : Matrix ι ι ℂ) = (z : ℂ) • (B : Matrix ι ι ℂ)

namespace PhaseEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Phase equivalence is reflexive. -/
@[refl]
theorem refl (A : UMat ι) : PhaseEq A A := by
  refine ⟨1, ?_⟩
  simp

/-- Phase equivalence is symmetric; the inverse circle element is the reverse phase. -/
@[symm]
theorem symm {A B : UMat ι} (h : PhaseEq A B) : PhaseEq B A := by
  rcases h with ⟨z, hz⟩
  refine ⟨z⁻¹, ?_⟩
  rw [hz]
  simp [smul_smul]

/-- Phase equivalence is transitive; phase witnesses multiply in order. -/
@[trans]
theorem trans {A B C : UMat ι} (hAB : PhaseEq A B) (hBC : PhaseEq B C) :
    PhaseEq A C := by
  rcases hAB with ⟨z, hz⟩
  rcases hBC with ⟨w, hw⟩
  refine ⟨z * w, ?_⟩
  rw [hz, hw, Circle.coe_mul, smul_smul]

/-- Multiplication respects phase equivalence in both arguments.

This is the form used when composing denotations of chronological circuit
segments.
-/
theorem mul {A₁ A₂ B₁ B₂ : UMat ι}
    (h₁ : PhaseEq A₁ B₁) (h₂ : PhaseEq A₂ B₂) :
    PhaseEq (A₁ * A₂) (B₁ * B₂) := by
  rcases h₁ with ⟨z, hz⟩
  rcases h₂ with ⟨w, hw⟩
  refine ⟨z * w, ?_⟩
  change (A₁ : Matrix ι ι ℂ) * (A₂ : Matrix ι ι ℂ) =
    ((z * w : Circle) : ℂ) •
      ((B₁ : Matrix ι ι ℂ) * (B₂ : Matrix ι ι ℂ))
  rw [hz, hw, Circle.coe_mul]
  simp [mul_comm, smul_smul]

end PhaseEq

/-- Regard a unit-circle complex number as a star-unitary scalar. -/
def circleToUnitary (z : Circle) : unitary ℂ :=
  ⟨(z : ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · calc
        star (z : ℂ) * (z : ℂ) = (Complex.normSq (z : ℂ) : ℂ) := by
          rw [Complex.star_def]
          exact Complex.normSq_eq_conj_mul_self.symm
        _ = 1 := by simp
    · calc
        (z : ℂ) * star (z : ℂ) = (Complex.normSq (z : ℂ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        _ = 1 := by simp⟩

/-- Coercing `circleToUnitary z` recovers the original complex phase. -/
@[simp]
theorem circleToUnitary_coe (z : Circle) : (circleToUnitary z : ℂ) = (z : ℂ) :=
  rfl

/-- The exact global-phase gate `z I` on the computational basis of `n` qubits.

Its result type packages the proof that `z I` is unitary.
-/
def globalPhase {n : ℕ} (z : Circle) : UMat (Basis n) :=
  circleToUnitary z • (1 : UMat (Basis n))

/-- The matrix underlying `globalPhase z` is the scalar matrix `z I`. -/
@[simp]
theorem globalPhase_coe {n : ℕ} (z : Circle) :
    (globalPhase (n := n) z : Matrix (Basis n) (Basis n) ℂ) =
      (z : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ) :=
  rfl

/-- Entrywise semantics of the global-phase gate. -/
@[simp]
theorem globalPhase_apply {n : ℕ} (z : Circle) (x y : Basis n) :
    globalPhase (n := n) z x y = if x = y then (z : ℂ) else 0 := by
  simp [globalPhase_coe, Matrix.one_apply]

/-- The trivial circle phase denotes the identity matrix. -/
@[simp]
theorem globalPhase_one {n : ℕ} :
    globalPhase (n := n) (1 : Circle) = 1 := by
  apply Matrix.UnitaryGroup.ext
  intro x y
  simp [Matrix.one_apply]

/-- Multiplying global phases corresponds to multiplication in `Circle`. -/
theorem globalPhase_mul_globalPhase {n : ℕ} (z w : Circle) :
    globalPhase (n := n) (z * w) =
      globalPhase (n := n) z * globalPhase (n := n) w := by
  apply Subtype.ext
  change ((z * w : Circle) : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ) =
    ((z : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ)) *
      ((w : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ))
  simp [Circle.coe_mul, mul_comm, smul_smul]

/-- Left multiplication by a global phase is scalar multiplication of the matrix. -/
theorem globalPhase_mul_coe {n : ℕ} (z : Circle) (U : UMat (Basis n)) :
    (globalPhase (n := n) z * U : Matrix (Basis n) (Basis n) ℂ) =
      (z : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ) := by
  change ((z : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ)) *
      (U : Matrix (Basis n) (Basis n) ℂ) =
    (z : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ)
  simp

/-- Right multiplication by a global phase has the same scalar-matrix effect. -/
theorem mul_globalPhase_coe {n : ℕ} (U : UMat (Basis n)) (z : Circle) :
    (U * globalPhase (n := n) z : Matrix (Basis n) (Basis n) ℂ) =
      (z : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ) := by
  change (U : Matrix (Basis n) (Basis n) ℂ) *
      ((z : ℂ) • (1 : Matrix (Basis n) (Basis n) ℂ)) =
    (z : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ)
  simp

/-- Applying a global phase produces a phase-equivalent unitary. -/
theorem PhaseEq.globalPhase_mul {n : ℕ} (z : Circle) (U : UMat (Basis n)) :
    PhaseEq (globalPhase (n := n) z * U) U :=
  ⟨z, globalPhase_mul_coe z U⟩

/-- A global phase on the right also produces a phase-equivalent unitary. -/
theorem PhaseEq.mul_globalPhase {n : ℕ} (U : UMat (Basis n)) (z : Circle) :
    PhaseEq (U * globalPhase (n := n) z) U :=
  ⟨z, mul_globalPhase_coe U z⟩

end QuantumCircuit
