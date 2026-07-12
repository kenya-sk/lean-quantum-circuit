import QuantumCircuit.Circuit.Rotations

/-!
# Euler Z-Y-Z decomposition of one-qubit unitaries

Every `U(2)` matrix is written as a unit complex global phase followed by the
`Rz-Ry-Rz` convention fixed in `QuantumCircuit.Circuit.Rotations`.
-/

namespace QuantumCircuit

/-! ## Separating the determinant phase -/

/-- A point of `Circle`, regarded as a scalar unitary. -/
private def circleUnitary (z : Circle) : unitary ℂ :=
  ⟨(z : ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change star (z : ℂ) * (z : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero z)]
    · change (z : ℂ) * star (z : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        mul_inv_cancel₀ (Circle.coe_ne_zero z)]⟩

/-- The determinant of a unitary matrix, as a point of the unit circle. -/
private noncomputable def determinantCircle (U : U2) : Circle :=
  ⟨Matrix.det (U : Matrix (Fin 2) (Fin 2) ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)⟩

/-- A chosen square root on `Circle` of the determinant of `U`. -/
private noncomputable def determinantRoot (U : U2) : Circle :=
  Circle.exp (Complex.arg (determinantCircle U : ℂ) / 2)

/-- The chosen determinant phase squares to the determinant. -/
private theorem determinantRoot_sq (U : U2) :
    determinantRoot U ^ 2 = determinantCircle U := by
  rw [pow_two, determinantRoot, ← Circle.exp_add]
  rw [show Complex.arg (determinantCircle U : ℂ) / 2 +
      Complex.arg (determinantCircle U : ℂ) / 2 =
      Complex.arg (determinantCircle U : ℂ) by ring]
  exact Circle.exp_arg (determinantCircle U)

/-- Remove half of the determinant phase, producing a special unitary matrix. -/
private noncomputable def specialPart (U : U2) : U2 :=
  circleUnitary (determinantRoot U)⁻¹ • U

/-- The normalized part has determinant one. -/
private theorem specialPart_det (U : U2) :
    Matrix.det (specialPart U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  let z := determinantRoot U
  have hzCircle : z ^ 2 = determinantCircle U := determinantRoot_sq U
  have hz : (z : ℂ) ^ 2 = Matrix.det (U : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa only [Circle.coe_pow, determinantCircle] using
      congrArg ((↑) : Circle → ℂ) hzCircle
  change Matrix.det (((z : ℂ)⁻¹) • (U : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [← hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero z))]

/-- Restoring the chosen determinant phase recovers the original matrix. -/
private theorem phase_smul_specialPart (U : U2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (determinantRoot U : ℂ) •
        (specialPart U : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp [specialPart, circleUnitary, Circle.coe_ne_zero]

/-! ## The special-unitary normal form -/

/-- A two-dimensional unitary of determinant one has the standard `SU(2)` shape. -/
private theorem specialUnitary_shape (S : U2)
    (hdet : Matrix.det (S : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    S 1 1 = star (S 0 0) ∧ S 1 0 = -star (S 0 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := S
  have hadjLeft : Matrix.adjugate A * A = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  have hright : A * star A = 1 :=
    Matrix.mem_unitaryGroup_iff.mp S.property
  have hadj : Matrix.adjugate A = star A :=
    left_inv_eq_right_inv hadjLeft hright
  constructor
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj
    rw [Matrix.adjugate_fin_two] at h
    simpa [A, Matrix.star_apply] using h
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj
    rw [Matrix.adjugate_fin_two] at h
    have h' : -(S 1 0) = star (S 0 1) := by
      simpa [A, Matrix.star_apply] using h
    exact neg_eq_iff_eq_neg.mp h'

/-- The squared norms of the first row of a unitary sum to one. -/
private theorem unitary_firstRow_norm_sq (S : U2) :
    ‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 := by
  have hunit :
      (S : Matrix (Fin 2) (Fin 2) ℂ) *
          star (S : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp S.property
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hunit
  have hnormSqC :
      (Complex.normSq (S 0 0) : ℂ) + Complex.normSq (S 0 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply, Complex.mul_conj] using h00
  have hnormSq :
      Complex.normSq (S 0 0) + Complex.normSq (S 0 1) = 1 := by
    exact_mod_cast hnormSqC
  simpa only [Complex.normSq_eq_norm_sq] using hnormSq

/-! ## The explicit Z-Y-Z matrix -/

/-- Entrywise product formula for the adopted `Rz-Ry-Rz` convention. -/
private theorem coe_rz_mul_ry_mul_rz (α β γ : ℝ) :
    ((rz α * ry β * rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (β / 2) : ℂ) *
            Complex.exp ((-(α + γ) / 2 : ℝ) * Complex.I),
          -(Real.sin (β / 2) : ℂ) *
            Complex.exp ((-(α - γ) / 2 : ℝ) * Complex.I);
         (Real.sin (β / 2) : ℂ) *
            Complex.exp (((α - γ) / 2 : ℝ) * Complex.I),
         (Real.cos (β / 2) : ℂ) *
            Complex.exp (((α + γ) / 2 : ℝ) * Complex.I)] := by
  change (((rz α : U2) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((ry β : U2) : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_rz, coe_ry, coe_rz, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
    rw [show Complex.exp (-(α : ℂ) / 2 * Complex.I) *
          Complex.cos ((β : ℂ) / 2) *
          Complex.exp (-(γ : ℂ) / 2 * Complex.I) =
        Complex.cos ((β : ℂ) / 2) *
          (Complex.exp (-(α : ℂ) / 2 * Complex.I) *
           Complex.exp (-(γ : ℂ) / 2 * Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  · simp
    rw [show Complex.exp (-(α : ℂ) / 2 * Complex.I) *
          Complex.sin ((β : ℂ) / 2) *
          Complex.exp ((γ : ℂ) / 2 * Complex.I) =
        Complex.sin ((β : ℂ) / 2) *
          (Complex.exp (-(α : ℂ) / 2 * Complex.I) *
           Complex.exp ((γ : ℂ) / 2 * Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  · simp
    rw [show Complex.exp ((α : ℂ) / 2 * Complex.I) *
          Complex.sin ((β : ℂ) / 2) *
          Complex.exp (-(γ : ℂ) / 2 * Complex.I) =
        Complex.sin ((β : ℂ) / 2) *
          (Complex.exp ((α : ℂ) / 2 * Complex.I) *
           Complex.exp (-(γ : ℂ) / 2 * Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2
    ring
  · simp
    rw [show Complex.exp ((α : ℂ) / 2 * Complex.I) *
          Complex.cos ((β : ℂ) / 2) *
          Complex.exp ((γ : ℂ) / 2 * Complex.I) =
        Complex.cos ((β : ℂ) / 2) *
          (Complex.exp ((α : ℂ) / 2 * Complex.I) *
           Complex.exp ((γ : ℂ) / 2 * Complex.I)) by ring,
      ← Complex.exp_add]
    congr 2
    ring

/-- The conjugate form of complex polar reconstruction, valid also at zero. -/
private theorem norm_mul_exp_neg_arg_mul_I (x : ℂ) :
    (‖x‖ : ℂ) * Complex.exp ((-Complex.arg x : ℝ) * Complex.I) = star x := by
  have hexp :
      Complex.exp ((-Complex.arg x : ℝ) * Complex.I) =
        star (Complex.exp (Complex.arg x * Complex.I)) := by
    change Complex.exp ((-Complex.arg x : ℝ) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (Complex.arg x * Complex.I))
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [hexp]
  have h := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I x)
  rw [map_mul] at h
  have hnorm : (starRingEnd ℂ) (‖x‖ : ℂ) = (‖x‖ : ℂ) := by
    simp
  rw [hnorm] at h
  exact h

/-! ## Euler angles for determinant-one unitaries -/

/-- A two-dimensional special unitary admits the adopted `Rz-Ry-Rz` form. -/
private theorem exists_euler_zyz_of_det_one (S : U2)
    (hdet : Matrix.det (S : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    ∃ α β γ : ℝ,
      (S : Matrix (Fin 2) (Fin 2) ℂ) =
        ((rz α * ry β * rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  let a : ℂ := S 0 0
  let b : ℂ := S 0 1
  let p : ℝ := Complex.arg a
  let q : ℝ := Complex.arg (-b)
  let β : ℝ := 2 * Real.arccos ‖a‖
  let α : ℝ := -(p + q)
  let γ : ℝ := q - p
  have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    simpa only [a, b] using unitary_firstRow_norm_sq S
  have haSq : ‖a‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖b‖]
  have haLe : ‖a‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg a) zero_le_one).mp haSq
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by simp [β]]
    exact Real.cos_arccos (by nlinarith [norm_nonneg a]) haLe
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by simp [β], Real.sin_arccos]
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by nlinarith [hnorm]]
    exact Real.sqrt_sq (norm_nonneg b)
  have haPolar :
      (‖a‖ : ℂ) * Complex.exp (p * Complex.I) = a := by
    simpa only [p] using Complex.norm_mul_exp_arg_mul_I a
  have hbPolar :
      (‖b‖ : ℂ) * Complex.exp (q * Complex.I) = -b := by
    simpa only [q, norm_neg] using Complex.norm_mul_exp_arg_mul_I (-b)
  have haPolarStar :
      (‖a‖ : ℂ) * Complex.exp ((-p : ℝ) * Complex.I) = star a := by
    simpa only [p] using norm_mul_exp_neg_arg_mul_I a
  have hbPolarStar :
      (‖b‖ : ℂ) * Complex.exp ((-q : ℝ) * Complex.I) = -star b := by
    simpa only [q, norm_neg, star_neg] using norm_mul_exp_neg_arg_mul_I (-b)
  have hshape : S 1 1 = star a ∧ S 1 0 = -star b := by
    simpa only [a, b] using specialUnitary_shape S hdet
  have h00angle : -(α + γ) / 2 = p := by
    simp only [α, γ]
    ring
  have h01angle : -(α - γ) / 2 = q := by
    simp only [α, γ]
    ring
  have h10angle : (α - γ) / 2 = -q := by
    simp only [α, γ]
    ring
  have h11angle : (α + γ) / 2 = -p := by
    simp only [α, γ]
    ring
  refine ⟨α, β, γ, ?_⟩
  rw [coe_rz_mul_ry_mul_rz, hcos, hsin]
  ext i j
  fin_cases i <;> fin_cases j
  · change a = (‖a‖ : ℂ) * Complex.exp ((-(α + γ) / 2 : ℝ) * Complex.I)
    rw [h00angle, haPolar]
  · change b = -(‖b‖ : ℂ) * Complex.exp ((-(α - γ) / 2 : ℝ) * Complex.I)
    rw [h01angle]
    calc
      b = -((‖b‖ : ℂ) * Complex.exp (q * Complex.I)) := by rw [hbPolar]; ring
      _ = -(‖b‖ : ℂ) * Complex.exp (q * Complex.I) := by ring
  · change S 1 0 = (‖b‖ : ℂ) * Complex.exp (((α - γ) / 2 : ℝ) * Complex.I)
    rw [h10angle, hbPolarStar, hshape.2]
  · change S 1 1 = (‖a‖ : ℂ) * Complex.exp (((α + γ) / 2 : ℝ) * Complex.I)
    rw [h11angle, haPolarStar, hshape.1]

/-! ## Euler decomposition for arbitrary one-qubit unitaries -/

/-- Every one-qubit unitary is a global phase times an `Rz-Ry-Rz` product.

The global phase is the chosen unit-circle square root of the determinant.  The
angles use the complex arguments of the first-row entries of the resulting
special unitary and therefore cover zero entries without exceptional cases.
-/
theorem exists_euler_zyz (U : U2) :
    ∃ z : Circle, ∃ α β γ : ℝ,
      (U : Matrix (Fin 2) (Fin 2) ℂ) =
        (z : ℂ) •
          ((rz α * ry β * rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨α, β, γ, hspecial⟩ :=
    exists_euler_zyz_of_det_one (specialPart U) (specialPart_det U)
  refine ⟨determinantRoot U, α, β, γ, ?_⟩
  calc
    (U : Matrix (Fin 2) (Fin 2) ℂ) =
        (determinantRoot U : ℂ) •
          (specialPart U : Matrix (Fin 2) (Fin 2) ℂ) :=
      phase_smul_specialPart U
    _ = (determinantRoot U : ℂ) •
          ((rz α * ry β * rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hspecial]

/-- The assertion that a tuple contains valid `Rz-Ry-Rz` Euler data for `U`. -/
private def IsEulerZYZ (U : U2) (data : Circle × ℝ × ℝ × ℝ) : Prop :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) =
    (data.1 : ℂ) •
      ((rz data.2.1 * ry data.2.2.1 * rz data.2.2.2 : U2) :
        Matrix (Fin 2) (Fin 2) ℂ)

/-- Valid Euler data exists in tuple form. -/
private theorem exists_eulerZYZ_data (U : U2) :
    ∃ data : Circle × ℝ × ℝ × ℝ, IsEulerZYZ U data := by
  obtain ⟨z, α, β, γ, h⟩ := exists_euler_zyz U
  exact ⟨(z, α, β, γ), h⟩

/-- A chosen exact Euler decomposition `(phase, α, β, γ)` of a one-qubit unitary. -/
noncomputable def eulerZYZ (U : U2) : Circle × ℝ × ℝ × ℝ :=
  Classical.choose (exists_eulerZYZ_data U)

/-- The tuple returned by `eulerZYZ` exactly reconstructs its input unitary. -/
theorem eulerZYZ_correct (U : U2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) =
      ((eulerZYZ U).1 : ℂ) •
        ((rz (eulerZYZ U).2.1 * ry (eulerZYZ U).2.2.1 *
            rz (eulerZYZ U).2.2.2 : U2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Classical.choose_spec (exists_eulerZYZ_data U)

end QuantumCircuit
