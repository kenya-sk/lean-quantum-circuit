import QuantumCircuit.PhaseEq

/-!
# Approximation up to global phase

This module equips finite unitary matrices with the `L²` operator-norm
approximation relation used by approximate circuit synthesis.  Its results
are independent of any particular gate set.
-/

namespace QuantumCircuit

open scoped Matrix.Norms.L2Operator

/-- `A` approximates `B` to tolerance `ε`, up to a global phase.

The norm is the `L²` operator norm.  The strict inequality is convenient for
density statements and leaves room for allocating a global error budget.
-/
def ApproxPhaseEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (A B : UMat ι) : Prop :=
  ∃ z : Circle,
    ‖(A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)‖ < ε

namespace ApproxPhaseEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An approximation can be weakened to any larger tolerance. -/
theorem mono {ε δ : ℝ} {A B : UMat ι} (h : ApproxPhaseEq ε A B) (hεδ : ε ≤ δ) :
    ApproxPhaseEq δ A B := by
  rcases h with ⟨z, hz⟩
  exact ⟨z, hz.trans_le hεδ⟩

/-- An approximation tolerance is necessarily positive. -/
theorem tolerance_pos {ε : ℝ} {A B : UMat ι} (h : ApproxPhaseEq ε A B) :
    0 < ε := by
  rcases h with ⟨z, hz⟩
  exact (norm_nonneg _).trans_lt hz

/-- Every unitary approximates itself at every positive tolerance. -/
@[refl]
theorem refl (A : UMat ι) {ε : ℝ} (hε : 0 < ε) :
    ApproxPhaseEq ε A A := by
  refine ⟨1, ?_⟩
  simpa using hε

/-- Exact phase equivalence implies approximation at every positive tolerance. -/
theorem of_phaseEq {ε : ℝ} {A B : UMat ι} (h : PhaseEq A B) (hε : 0 < ε) :
    ApproxPhaseEq ε A B := by
  rcases h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hz, sub_self, norm_zero]
  exact hε

/-- Projective approximation is symmetric, with the same error tolerance. -/
@[symm]
theorem symm {ε : ℝ} {A B : UMat ι} (h : ApproxPhaseEq ε A B) :
    ApproxPhaseEq ε B A := by
  rcases h with ⟨z, hz⟩
  refine ⟨z⁻¹, ?_⟩
  have hsub :
      (B : Matrix ι ι ℂ) - ((z⁻¹ : Circle) : ℂ) • (A : Matrix ι ι ℂ) =
        ((z⁻¹ : Circle) : ℂ) •
          ((z : ℂ) • (B : Matrix ι ι ℂ) - (A : Matrix ι ι ℂ)) := by
    simp [smul_sub, smul_smul]
  rw [hsub, norm_smul]
  calc
    ‖(((z⁻¹ : Circle) : ℂ))‖ *
          ‖(z : ℂ) • (B : Matrix ι ι ℂ) - (A : Matrix ι ι ℂ)‖ =
        ‖(A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)‖ := by
      simp [norm_sub_rev]
    _ < ε := hz

/-- Additive transitivity of projective approximation. -/
@[trans]
theorem trans {ε δ : ℝ} {A B C : UMat ι}
    (hAB : ApproxPhaseEq ε A B) (hBC : ApproxPhaseEq δ B C) :
    ApproxPhaseEq (ε + δ) A C := by
  rcases hAB with ⟨z, hz⟩
  rcases hBC with ⟨w, hw⟩
  refine ⟨z * w, ?_⟩
  have hsub :
      (A : Matrix ι ι ℂ) - (((z * w : Circle) : ℂ) • (C : Matrix ι ι ℂ)) =
        ((A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)) +
          (z : ℂ) •
            ((B : Matrix ι ι ℂ) - (w : ℂ) • (C : Matrix ι ι ℂ)) := by
    simp [Circle.coe_mul, smul_sub, smul_smul]
  rw [hsub]
  calc
    ‖((A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)) +
        (z : ℂ) • ((B : Matrix ι ι ℂ) - (w : ℂ) • (C : Matrix ι ι ℂ))‖
        ≤ ‖(A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)‖ +
            ‖(z : ℂ) •
              ((B : Matrix ι ι ℂ) - (w : ℂ) • (C : Matrix ι ι ℂ))‖ :=
          norm_add_le _ _
    _ = ‖(A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)‖ +
          ‖(B : Matrix ι ι ℂ) - (w : ℂ) • (C : Matrix ι ι ℂ)‖ := by
            rw [norm_smul]
            simp
    _ < ε + δ := add_lt_add hz hw

/-- Exact phase equivalence on the left contributes no approximation error. -/
theorem phaseEq_trans {ε : ℝ} {A B C : UMat ι}
    (hAB : PhaseEq A B) (hBC : ApproxPhaseEq ε B C) :
    ApproxPhaseEq ε A C := by
  rcases hAB with ⟨z, hz⟩
  rcases hBC with ⟨w, hw⟩
  refine ⟨z * w, ?_⟩
  have hsub :
      (A : Matrix ι ι ℂ) - (((z * w : Circle) : ℂ) • (C : Matrix ι ι ℂ)) =
        (z : ℂ) •
          ((B : Matrix ι ι ℂ) - (w : ℂ) • (C : Matrix ι ι ℂ)) := by
    rw [hz]
    simp [Circle.coe_mul, smul_sub, smul_smul]
  rw [hsub, norm_smul]
  simpa using hw

/-- Exact phase equivalence on the right contributes no approximation error. -/
theorem trans_phaseEq {ε : ℝ} {A B C : UMat ι}
    (hAB : ApproxPhaseEq ε A B) (hBC : PhaseEq B C) :
    ApproxPhaseEq ε A C :=
  (phaseEq_trans hBC.symm hAB.symm).symm

/-- Right multiplication by a unitary preserves projective approximation and
its tolerance. -/
theorem mul_right {ε : ℝ} {A B : UMat ι} (h : ApproxPhaseEq ε A B)
    (U : UMat ι) :
    ApproxPhaseEq ε (A * U) (B * U) := by
  rcases h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hsub :
      ((A * U : UMat ι) : Matrix ι ι ℂ) -
          (z : ℂ) • ((B * U : UMat ι) : Matrix ι ι ℂ) =
        ((A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)) *
          (U : Matrix ι ι ℂ) := by
    simp [sub_mul]
  rw [hsub, CStarRing.norm_mul_coe_unitary]
  exact hz

/-- Left multiplication by a unitary preserves projective approximation and
its tolerance. -/
theorem mul_left (U : UMat ι) {ε : ℝ} {A B : UMat ι}
    (h : ApproxPhaseEq ε A B) :
    ApproxPhaseEq ε (U * A) (U * B) := by
  rcases h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hsub :
      ((U * A : UMat ι) : Matrix ι ι ℂ) -
          (z : ℂ) • ((U * B : UMat ι) : Matrix ι ι ℂ) =
        (U : Matrix ι ι ℂ) *
          ((A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)) := by
    simp [mul_sub]
  rw [hsub, CStarRing.norm_coe_unitary_mul]
  exact hz

/-- Multiplication of unitary matrices adds projective approximation errors. -/
theorem mul {ε δ : ℝ} {A₁ A₂ B₁ B₂ : UMat ι}
    (h₁ : ApproxPhaseEq ε A₁ B₁) (h₂ : ApproxPhaseEq δ A₂ B₂) :
    ApproxPhaseEq (ε + δ) (A₁ * A₂) (B₁ * B₂) :=
  (mul_right h₁ A₂).trans (mul_left B₁ h₂)

/-- Pointwise projective approximations for two aligned lists, carrying one
error budget per matrix pair. -/
inductive Listwise : List ℝ → List (UMat ι) → List (UMat ι) → Prop
  | nil : Listwise [] [] []
  | cons {ε : ℝ} {A B : UMat ι} {errors : List ℝ}
      {actual target : List (UMat ι)} :
      ApproxPhaseEq ε A B →
      Listwise errors actual target →
      Listwise (ε :: errors) (A :: actual) (B :: target)

/-- A telescoping error bound for chronological products.

If the sum of the local budgets is strictly below the requested global
tolerance, this also covers the empty-list case without assigning a
spurious positive error to the identity.
-/
theorem chronologicalProduct_listwise
    {errors : List ℝ} {actual target : List (UMat ι)}
    (h : Listwise errors actual target) {ε : ℝ}
    (hsum : errors.sum < ε) :
    ApproxPhaseEq ε (chronologicalProduct actual) (chronologicalProduct target) := by
  induction h generalizing ε with
  | nil =>
      exact refl 1 (by simpa using hsum)
  | @cons δ A B errors actual target hhead htail ih =>
      have htailBudget : errors.sum < ε - δ := by
        simp only [List.sum_cons] at hsum
        linarith
      have htailApprox :
          ApproxPhaseEq (ε - δ)
            (chronologicalProduct actual) (chronologicalProduct target) :=
        ih htailBudget
      simpa only [chronologicalProduct_cons, sub_add_cancel] using
        htailApprox.mul hhead

/-- Telescoping with an explicit positive slack above the sum of local
budgets. -/
theorem chronologicalProduct_listwise_add
    {errors : List ℝ} {actual target : List (UMat ι)}
    (h : Listwise errors actual target) {slack : ℝ} (hslack : 0 < slack) :
    ApproxPhaseEq (errors.sum + slack)
      (chronologicalProduct actual) (chronologicalProduct target) :=
  chronologicalProduct_listwise h (by linarith)

/-- Uniform-budget specialization of the chronological telescoping bound. -/
theorem chronologicalProduct_forall₂
    {δ ε : ℝ} {actual target : List (UMat ι)}
    (h : List.Forall₂ (ApproxPhaseEq δ) actual target)
    (hbudget : (actual.length : ℝ) * δ < ε) :
    ApproxPhaseEq ε (chronologicalProduct actual) (chronologicalProduct target) := by
  induction h generalizing ε with
  | nil =>
      exact refl 1 (by simpa using hbudget)
  | @cons A B actual target hhead htail ih =>
      have htailBudget : (actual.length : ℝ) * δ < ε - δ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hbudget
        nlinarith
      have htailApprox :
          ApproxPhaseEq (ε - δ)
            (chronologicalProduct actual) (chronologicalProduct target) :=
        ih htailBudget
      simpa only [chronologicalProduct_cons, sub_add_cancel] using
        htailApprox.mul hhead

end ApproxPhaseEq

end QuantumCircuit
