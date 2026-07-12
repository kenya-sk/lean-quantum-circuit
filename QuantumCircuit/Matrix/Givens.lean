import QuantumCircuit.Basic

/-!
# Complex Givens rotations

This module constructs the angle-free two-dimensional Givens rotation used to
eliminate matrix entries.  For `a b : ℂ`, its normalization radius is

`sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)`.

When that radius is nonzero, the matrix is

`!![conj a / r, conj b / r; -b / r, a / r]`.

At the zero pair it is defined to be the identity.  The construction uses only
complex algebra and the nonnegative real square root; no angular parametrization
is involved.
-/

namespace QuantumCircuit

open scoped Matrix ComplexConjugate

/-- The nonnegative normalization radius of the complex pair `(a, b)`. -/
noncomputable def givensRadius (a b : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq a + Complex.normSq b)

/-- The radicand defining `givensRadius` is nonnegative. -/
theorem givens_radicand_nonneg (a b : ℂ) :
    0 ≤ Complex.normSq a + Complex.normSq b :=
  add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)

/-- A Givens radius is nonnegative. -/
theorem givensRadius_nonneg (a b : ℂ) : 0 ≤ givensRadius a b :=
  Real.sqrt_nonneg _

/-- Squaring the Givens radius recovers the sum of squared norms. -/
theorem givensRadius_sq (a b : ℂ) :
    givensRadius a b ^ 2 = Complex.normSq a + Complex.normSq b := by
  exact Real.sq_sqrt (givens_radicand_nonneg a b)

/-- The Givens radius vanishes exactly at the zero pair. -/
theorem givensRadius_eq_zero_iff (a b : ℂ) :
    givensRadius a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hr
    have hsum : Complex.normSq a + Complex.normSq b = 0 := by
      rw [← givensRadius_sq a b, hr]
      norm_num
    obtain ⟨ha, hb⟩ :=
      (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg a)
        (Complex.normSq_nonneg b)).mp hsum
    exact ⟨Complex.normSq_eq_zero.mp ha, Complex.normSq_eq_zero.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    simp [givensRadius, Complex.normSq_zero]

/--
The raw Givens matrix.  It is the identity at `(0, 0)` and otherwise is the
normalized algebraic block from the specification.
-/
noncomputable def givensMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := givensRadius a b
  if r = 0 then
    1
  else
    !![conj a / (r : ℂ), conj b / (r : ℂ);
       -b / (r : ℂ),             a / (r : ℂ)]

/-- The raw Givens matrix is unitary. -/
theorem givensMatrix_isUnitary (a b : ℂ) :
    givensMatrix a b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold givensMatrix
  dsimp only
  split_ifs with hr
  · simp
  · have hrC : (givensRadius a b : ℂ) ≠ 0 := by
      exact_mod_cast hr
    have hrSqR : givensRadius a b * givensRadius a b =
        Complex.normSq a + Complex.normSq b := by
      simpa only [pow_two] using givensRadius_sq a b
    have hrSqC : (givensRadius a b : ℂ) * (givensRadius a b : ℂ) =
        (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) := by
      exact_mod_cast hrSqR
    have hstar :
        star (!![conj a / (givensRadius a b : ℂ),
                 conj b / (givensRadius a b : ℂ);
                 -b / (givensRadius a b : ℂ),
                 a / (givensRadius a b : ℂ)] :
            Matrix (Fin 2) (Fin 2) ℂ) =
          !![a / (givensRadius a b : ℂ),
             -conj b / (givensRadius a b : ℂ);
             b / (givensRadius a b : ℂ),
             conj a / (givensRadius a b : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_apply, Complex.conj_ofReal]
    rw [hstar, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · change
        (conj a / (givensRadius a b : ℂ)) *
              (a / (givensRadius a b : ℂ)) +
            (conj b / (givensRadius a b : ℂ)) *
              (b / (givensRadius a b : ℂ)) = 1
      field_simp [hrC]
      rw [← Complex.normSq_eq_conj_mul_self,
        ← Complex.normSq_eq_conj_mul_self]
      simpa only [pow_two] using hrSqC.symm
    · change
        (conj a / (givensRadius a b : ℂ)) *
              (-conj b / (givensRadius a b : ℂ)) +
            (conj b / (givensRadius a b : ℂ)) *
              (conj a / (givensRadius a b : ℂ)) = 0
      field_simp [hrC]
      ring
    · change
        (-b / (givensRadius a b : ℂ)) *
              (a / (givensRadius a b : ℂ)) +
            (a / (givensRadius a b : ℂ)) *
              (b / (givensRadius a b : ℂ)) = 0
      field_simp [hrC]
      ring
    · change
        (-b / (givensRadius a b : ℂ)) *
              (-conj b / (givensRadius a b : ℂ)) +
            (a / (givensRadius a b : ℂ)) *
              (conj a / (givensRadius a b : ℂ)) = 1
      field_simp [hrC]
      rw [Complex.mul_conj, Complex.mul_conj]
      simpa [add_comm, pow_two] using hrSqC.symm

/-- The two-dimensional unitary Givens rotation associated to `(a, b)`. -/
noncomputable def givens (a b : ℂ) : U2 :=
  ⟨givensMatrix a b, givensMatrix_isUnitary a b⟩

/-- The matrix underlying `givens` belongs to the unitary group. -/
theorem givens_isUnitary (a b : ℂ) :
    (givens a b : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  (givens a b).property

/-- The underlying matrix of `givens` is `givensMatrix`. -/
@[simp]
theorem coe_givens (a b : ℂ) :
    (givens a b : Matrix (Fin 2) (Fin 2) ℂ) = givensMatrix a b :=
  rfl

/-- Applying a Givens rotation to `(a, b)` produces its radius in component `0`. -/
theorem givens_mul_pair_first (a b : ℂ) :
    ((givens a b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![a, b]) 0 =
      (givensRadius a b : ℂ) := by
  rw [coe_givens]
  unfold givensMatrix
  dsimp only
  split_ifs with hr
  · obtain ⟨rfl, rfl⟩ := (givensRadius_eq_zero_iff a b).mp hr
    simp [Matrix.mulVec, dotProduct, hr]
  · have hrC : (givensRadius a b : ℂ) ≠ 0 := by
      exact_mod_cast hr
    have hrSqR : givensRadius a b * givensRadius a b =
        Complex.normSq a + Complex.normSq b := by
      simpa only [pow_two] using givensRadius_sq a b
    have hrSqC : (givensRadius a b : ℂ) * (givensRadius a b : ℂ) =
        (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) := by
      exact_mod_cast hrSqR
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change
      (conj a / (givensRadius a b : ℂ)) * a +
          (conj b / (givensRadius a b : ℂ)) * b =
        (givensRadius a b : ℂ)
    field_simp [hrC]
    rw [← Complex.normSq_eq_conj_mul_self,
      ← Complex.normSq_eq_conj_mul_self]
    simpa only [pow_two] using hrSqC.symm

/-- Applying a Givens rotation to `(a, b)` makes component `1` equal to zero. -/
theorem givens_mul_pair_second (a b : ℂ) :
    ((givens a b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![a, b]) 1 = 0 := by
  rw [coe_givens]
  unfold givensMatrix
  dsimp only
  split_ifs with hr
  · obtain ⟨rfl, rfl⟩ := (givensRadius_eq_zero_iff a b).mp hr
    simp [Matrix.mulVec, dotProduct]
  · have hrC : (givensRadius a b : ℂ) ≠ 0 := by
      exact_mod_cast hr
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change
      (-b / (givensRadius a b : ℂ)) * a +
          (a / (givensRadius a b : ℂ)) * b = 0
    field_simp [hrC]
    ring

end QuantumCircuit
