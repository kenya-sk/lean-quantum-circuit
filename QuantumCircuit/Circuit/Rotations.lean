import QuantumCircuit.Basic

/-!
# Single-qubit rotations

This module fixes the one-qubit rotation convention used by the synthesis
development.  We use column vectors and

* `Rz θ = diag (exp (-θ / 2 * I)) (exp (θ / 2 * I))`, and
* `Ry θ = !![cos (θ / 2), -sin (θ / 2); sin (θ / 2), cos (θ / 2)]`.

The Pauli `X` gate and the conjugation identities needed by controlled-gate
decompositions are included as well.
-/

namespace QuantumCircuit

open scoped Matrix

/-! ## A diagonal unitary helper -/

/-- The two-dimensional diagonal unitary whose diagonal entries lie on `Circle`. -/
private def circleDiagonal (a b : Circle) : U2 :=
  ⟨Matrix.diagonal ![(a : ℂ), (b : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one]
    funext i
    fin_cases i
    · change star (a : ℂ) * (a : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero a)]
    · change star (b : ℂ) * (b : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero b)]⟩

@[simp]
private theorem circleDiagonal_apply_zero_zero (a b : Circle) :
    circleDiagonal a b 0 0 = (a : ℂ) := by
  simp [circleDiagonal]

@[simp]
private theorem circleDiagonal_apply_zero_one (a b : Circle) :
    circleDiagonal a b 0 1 = 0 := by
  simp [circleDiagonal]

@[simp]
private theorem circleDiagonal_apply_one_zero (a b : Circle) :
    circleDiagonal a b 1 0 = 0 := by
  simp [circleDiagonal]

@[simp]
private theorem circleDiagonal_apply_one_one (a b : Circle) :
    circleDiagonal a b 1 1 = (b : ℂ) := by
  simp [circleDiagonal]

/-! ## Rotation gates -/

/-- Rotation about the `z` axis by `θ`.

Its diagonal entries are `exp (-θ / 2 * I)` and `exp (θ / 2 * I)`.
-/
noncomputable def rz (θ : ℝ) : U2 :=
  circleDiagonal (Circle.exp (-θ / 2)) (Circle.exp (θ / 2))

/-- The matrix underlying `Rz θ` is unitary. -/
theorem rz_mem_unitaryGroup (θ : ℝ) :
    (rz θ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (rz θ).property

/-- The `(0,0)` entry of `Rz θ`. -/
@[simp]
theorem rz_apply_zero_zero (θ : ℝ) :
    rz θ 0 0 = Complex.exp ((-θ / 2 : ℝ) * Complex.I) :=
  rfl

/-- The `(0,1)` entry of `Rz θ`. -/
@[simp]
theorem rz_apply_zero_one (θ : ℝ) : rz θ 0 1 = 0 := by
  simp [rz]

/-- The `(1,0)` entry of `Rz θ`. -/
@[simp]
theorem rz_apply_one_zero (θ : ℝ) : rz θ 1 0 = 0 := by
  simp [rz]

/-- The `(1,1)` entry of `Rz θ`. -/
@[simp]
theorem rz_apply_one_one (θ : ℝ) :
    rz θ 1 1 = Complex.exp ((θ / 2 : ℝ) * Complex.I) :=
  rfl

/-- Matrix form of `Rz θ` in the fixed computational basis. -/
theorem coe_rz (θ : ℝ) :
    (rz θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp ((-θ / 2 : ℝ) * Complex.I), 0;
         0, Complex.exp ((θ / 2 : ℝ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Rotation about the `y` axis by `θ`.

The entries are real, embedded canonically into `ℂ`.
-/
noncomputable def ry (θ : ℝ) : U2 :=
  let c := Real.cos (θ / 2)
  let s := Real.sin (θ / 2)
  ⟨!![(c : ℂ), -(s : ℂ);
       (s : ℂ),  (c : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar :
        star (!![(c : ℂ), -(s : ℂ);
                 (s : ℂ),  (c : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![(c : ℂ),  (s : ℂ);
             -(s : ℂ), (c : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_apply]
    rw [hstar, Matrix.mul_fin_two, Matrix.one_fin_two]
    have htrig : c * c + s * s = 1 := by
      simpa [c, s, pow_two] using Real.cos_sq_add_sin_sq (θ / 2)
    have htrigC : (c : ℂ) * c + (s : ℂ) * s = 1 := by
      exact_mod_cast htrig
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using htrigC
    · simp
      ring
    · simp
      ring
    · simp
      calc
        (s : ℂ) * s + (c : ℂ) * c = c * c + s * s := by ring
        _ = 1 := htrigC⟩

/-- The matrix underlying `Ry θ` is unitary. -/
theorem ry_mem_unitaryGroup (θ : ℝ) :
    (ry θ : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (ry θ).property

/-- The `(0,0)` entry of `Ry θ`. -/
@[simp]
theorem ry_apply_zero_zero (θ : ℝ) : ry θ 0 0 = Real.cos (θ / 2) :=
  rfl

/-- The `(0,1)` entry of `Ry θ`. -/
@[simp]
theorem ry_apply_zero_one (θ : ℝ) : ry θ 0 1 = -Real.sin (θ / 2) :=
  rfl

/-- The `(1,0)` entry of `Ry θ`. -/
@[simp]
theorem ry_apply_one_zero (θ : ℝ) : ry θ 1 0 = Real.sin (θ / 2) :=
  rfl

/-- The `(1,1)` entry of `Ry θ`. -/
@[simp]
theorem ry_apply_one_one (θ : ℝ) : ry θ 1 1 = Real.cos (θ / 2) :=
  rfl

/-- Matrix form of `Ry θ` in the fixed computational basis. -/
theorem coe_ry (θ : ℝ) :
    (ry θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
         (Real.sin (θ / 2) : ℂ),  (Real.cos (θ / 2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ## Pauli X -/

/-- The Pauli `X` (bit-flip) unitary. -/
def pauliX : U2 :=
  ⟨!![(0 : ℂ), 1;
       1, 0], by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar :
        star (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![(0 : ℂ), 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_apply]
    rw [hstar, Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num⟩

/-- The matrix underlying Pauli `X` is unitary. -/
theorem pauliX_mem_unitaryGroup :
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauliX.property

/-- The `(0,0)` entry of the Pauli `X` matrix. -/
@[simp] theorem pauliX_apply_zero_zero : pauliX 0 0 = 0 := rfl

/-- The `(0,1)` entry of the Pauli `X` matrix. -/
@[simp] theorem pauliX_apply_zero_one : pauliX 0 1 = 1 := rfl

/-- The `(1,0)` entry of the Pauli `X` matrix. -/
@[simp] theorem pauliX_apply_one_zero : pauliX 1 0 = 1 := rfl

/-- The `(1,1)` entry of the Pauli `X` matrix. -/
@[simp] theorem pauliX_apply_one_one : pauliX 1 1 = 0 := rfl

/-- Matrix form of the Pauli `X` gate. -/
theorem coe_pauliX :
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), 1; 1, 0] :=
  rfl

/-! ## Group laws -/

/-- `z` rotations add their angles. -/
theorem rz_add (θ φ : ℝ) : rz (θ + φ) = rz θ * rz φ := by
  apply Subtype.ext
  change (rz (θ + φ) : Matrix (Fin 2) (Fin 2) ℂ) =
    (rz θ : Matrix (Fin 2) (Fin 2) ℂ) * (rz φ : Matrix (Fin 2) (Fin 2) ℂ)
  rw [coe_rz, coe_rz, coe_rz, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · rw [show -(θ + φ) / 2 = -θ / 2 + -φ / 2 by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    simp
  · simp
  · simp
  · rw [show (θ + φ) / 2 = θ / 2 + φ / 2 by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    simp

/-- `y` rotations add their angles. -/
theorem ry_add (θ φ : ℝ) : ry (θ + φ) = ry θ * ry φ := by
  apply Subtype.ext
  change (ry (θ + φ) : Matrix (Fin 2) (Fin 2) ℂ) =
    (ry θ : Matrix (Fin 2) (Fin 2) ℂ) * (ry φ : Matrix (Fin 2) (Fin 2) ℂ)
  rw [coe_ry, coe_ry, coe_ry, Matrix.mul_fin_two]
  have hhalf : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j
  · rw [hhalf, Real.cos_add]
    push_cast
    simp
    ring
  · rw [hhalf, Real.sin_add]
    push_cast
    simp
  · rw [hhalf, Real.sin_add]
    push_cast
    simp
  · rw [hhalf, Real.cos_add]
    push_cast
    simp
    ring

/-- The inverse of `Rz θ` is `Rz (-θ)`. -/
theorem rz_inv (θ : ℝ) : (rz θ)⁻¹ = rz (-θ) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← rz_add]
  apply Subtype.ext
  change (rz (-θ + θ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [coe_rz, Matrix.one_fin_two]
  norm_num

/-- The inverse of `Ry θ` is `Ry (-θ)`. -/
theorem ry_inv (θ : ℝ) : (ry θ)⁻¹ = ry (-θ) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← ry_add]
  apply Subtype.ext
  change (ry (-θ + θ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [coe_ry, Matrix.one_fin_two]
  norm_num

/-! ## Conjugation by Pauli X -/

/-- Conjugating a `z` rotation by Pauli `X` negates its angle. -/
theorem x_mul_rz_mul_x (θ : ℝ) : pauliX * rz θ * pauliX = rz (-θ) := by
  apply Subtype.ext
  change ((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
      (rz θ : Matrix (Fin 2) (Fin 2) ℂ)) *
      (pauliX : Matrix (Fin 2) (Fin 2) ℂ) =
    (rz (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [coe_pauliX, coe_rz]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating a `y` rotation by Pauli `X` negates its angle. -/
theorem x_mul_ry_mul_x (θ : ℝ) : pauliX * ry θ * pauliX = ry (-θ) := by
  apply Subtype.ext
  change ((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
      (ry θ : Matrix (Fin 2) (Fin 2) ℂ)) *
      (pauliX : Matrix (Fin 2) (Fin 2) ℂ) =
    (ry (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [coe_pauliX, coe_ry]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  rw [show (-θ) / 2 = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end QuantumCircuit
