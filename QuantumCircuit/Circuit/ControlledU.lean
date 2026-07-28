import QuantumCircuit.Circuit.EulerZYZ
import QuantumCircuit.Circuit.Rotations
import QuantumCircuit.Circuit.Semantics

/-!
# Exact compilation of a singly controlled one-qubit unitary

This module implements the standard two-CNOT decomposition of a controlled
`U(2)` gate.  The gate list is chronological, so the target gates occur in the
order `C`, CNOT, `B`, CNOT, `A`, followed by the determinant phase on the
control wire.
-/

namespace QuantumCircuit

/-! ## Phase gates -/

/-- A diagonal two-dimensional unitary with unit-circle diagonal entries. -/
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

/-- The one-qubit phase gate `diag(1,z)`, used on the control wire. -/
noncomputable def phaseOnControl (z : Circle) : U2 :=
  circleDiagonal 1 z

/-- The `(0,0)` entry of `phaseOnControl`. -/
@[simp]
theorem phaseOnControl_apply_zero_zero (z : Circle) : phaseOnControl z 0 0 = 1 := by
  simp [phaseOnControl, circleDiagonal]

/-- The `(0,1)` entry of `phaseOnControl`. -/
@[simp]
theorem phaseOnControl_apply_zero_one (z : Circle) : phaseOnControl z 0 1 = 0 := by
  simp [phaseOnControl, circleDiagonal]

/-- The `(1,0)` entry of `phaseOnControl`. -/
@[simp]
theorem phaseOnControl_apply_one_zero (z : Circle) : phaseOnControl z 1 0 = 0 := by
  simp [phaseOnControl, circleDiagonal]

/-- The `(1,1)` entry of `phaseOnControl`. -/
@[simp]
theorem phaseOnControl_apply_one_one (z : Circle) : phaseOnControl z 1 1 = (z : ℂ) := by
  simp [phaseOnControl, circleDiagonal]

/-- Matrix form of the one-qubit control phase gate. -/
theorem coe_phaseOnControl (z : Circle) :
    (phaseOnControl z : Matrix (Fin 2) (Fin 2) ℂ) = !![(1 : ℂ), 0; 0, z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The scalar two-dimensional phase `z I`. -/
private noncomputable def scalarPhase (z : Circle) : U2 :=
  circleDiagonal z z

/-- Multiplication by `scalarPhase z` is scalar multiplication by `z`. -/
private theorem scalarPhase_mul (z : Circle) (V : U2) :
    (scalarPhase z : U2) * V =
      ⟨(z : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ), by
        exact Unitary.smul_mem_of_mem
          (by
            rw [Unitary.mem_iff]
            constructor
            · change star (z : ℂ) * (z : ℂ) = 1
              rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
                inv_mul_cancel₀ (Circle.coe_ne_zero z)]
            · change (z : ℂ) * star (z : ℂ) = 1
              rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
                mul_inv_cancel₀ (Circle.coe_ne_zero z)])
          V.property⟩ := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarPhase, circleDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply]

/-! ## The A-B-C decomposition

For the Euler decomposition
`U = z • (Rz α * Ry β * Rz γ)`, the factors `A`, `B`, and `C` below are
chosen to satisfy

* `A * B * C = 1`, and
* `z • (A * X * B * X * C) = U`.

These identities turn the control bit into a branch implemented by two CNOTs.
When the control is `false`, neither `X` is applied and the target sees the
identity `A * B * C`. When the control is `true`, both `X` gates are applied,
the target sees the phase-free part `A * X * B * X * C`, and `phaseOnControl z`
restores the determinant phase.
-/

/-- The global phase selected by the Euler decomposition of `U`. -/
noncomputable def controlledUPhase (U : U2) : Circle :=
  (eulerZYZ U).1

/-- The first Euler angle selected for `U`. -/
noncomputable def controlledUAlpha (U : U2) : ℝ :=
  (eulerZYZ U).2.1

/-- The middle Euler angle selected for `U`. -/
noncomputable def controlledUBeta (U : U2) : ℝ :=
  (eulerZYZ U).2.2.1

/-- The final Euler angle selected for `U`. -/
noncomputable def controlledUGamma (U : U2) : ℝ :=
  (eulerZYZ U).2.2.2

/-- The `A` factor in the two-CNOT controlled-unitary decomposition. -/
noncomputable def controlledUA (U : U2) : U2 :=
  rz (controlledUAlpha U) * ry (controlledUBeta U / 2)

/-- The `B` factor in the two-CNOT controlled-unitary decomposition. -/
noncomputable def controlledUB (U : U2) : U2 :=
  ry (-controlledUBeta U / 2) *
    rz (-(controlledUGamma U + controlledUAlpha U) / 2)

/-- The `C` factor in the two-CNOT controlled-unitary decomposition. -/
noncomputable def controlledUC (U : U2) : U2 :=
  rz ((controlledUGamma U - controlledUAlpha U) / 2)

/-- Pauli `X` is an involution. -/
private theorem pauliX_sq : pauliX * pauliX = 1 := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by Pauli `X` distributes over a product. -/
private theorem pauliX_conj_mul (P Q : U2) :
    pauliX * (P * Q) * pauliX =
      (pauliX * P * pauliX) * (pauliX * Q * pauliX) := by
  calc
    pauliX * (P * Q) * pauliX = pauliX * P * Q * pauliX := by
      simp only [mul_assoc]
    _ = pauliX * P * 1 * Q * pauliX := by simp
    _ = pauliX * P * (pauliX * pauliX) * Q * pauliX := by rw [pauliX_sq]
    _ = (pauliX * P * pauliX) * (pauliX * Q * pauliX) := by
      simp only [mul_assoc]

/-- The auxiliary factors satisfy `A * B * C = I`. -/
theorem controlledUA_mul_controlledUB_mul_controlledUC (U : U2) :
    controlledUA U * controlledUB U * controlledUC U = 1 := by
  let α := controlledUAlpha U
  let β := controlledUBeta U
  let γ := controlledUGamma U
  change (rz α * ry (β / 2)) *
      (ry (-β / 2) * rz (-(γ + α) / 2)) *
      rz ((γ - α) / 2) = 1
  have hy : ry (-β / 2) = (ry (β / 2))⁻¹ := by
    rw [ry_inv]
    congr 1
    ring
  rw [hy]
  simp [mul_assoc]
  rw [← rz_add]
  have hz : (-α + -γ) / 2 + (γ - α) / 2 = -α := by ring
  rw [hz]
  rw [← rz_inv]
  exact mul_inv_cancel (rz α)

/-- The non-phase part of the two-CNOT identity is the Euler rotation product. -/
private theorem controlledUA_X_B_X_C (U : U2) :
    controlledUA U * pauliX * controlledUB U * pauliX * controlledUC U =
      rz (controlledUAlpha U) * ry (controlledUBeta U) * rz (controlledUGamma U) := by
  let α := controlledUAlpha U
  let β := controlledUBeta U
  let γ := controlledUGamma U
  change (rz α * ry (β / 2)) * pauliX *
      (ry (-β / 2) * rz (-(γ + α) / 2)) * pauliX *
      rz ((γ - α) / 2) = rz α * ry β * rz γ
  rw [show (rz α * ry (β / 2)) * pauliX *
        (ry (-β / 2) * rz (-(γ + α) / 2)) * pauliX *
        rz ((γ - α) / 2) =
      (rz α * ry (β / 2)) *
        (pauliX * (ry (-β / 2) * rz (-(γ + α) / 2)) * pauliX) *
        rz ((γ - α) / 2) by simp only [mul_assoc]]
  rw [pauliX_conj_mul, x_mul_ry_mul_x, x_mul_rz_mul_x]
  have hy : -(-β / 2) = β / 2 := by ring
  have hz₁ : -(-(γ + α) / 2) = (γ + α) / 2 := by ring
  rw [hy, hz₁]
  simp only [mul_assoc]
  rw [← mul_assoc (ry (β / 2)) (ry (β / 2))]
  rw [← ry_add]
  have hySum : β / 2 + β / 2 = β := by ring
  rw [hySum]
  rw [← rz_add]
  have hzSum : (γ + α) / 2 + (γ - α) / 2 = γ := by ring
  rw [hzSum]

/-- Euler correctness in the factorization used by the controlled-unitary circuit. -/
theorem controlledU_decomposition (U : U2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (controlledUPhase U : ℂ) •
        ((controlledUA U * pauliX * controlledUB U * pauliX * controlledUC U : U2) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [controlledUA_X_B_X_C]
  exact eulerZYZ_correct U

/-! ## Target-block algebra -/

/-- Multiplication of target-block unitaries is pointwise multiplication of blocks. -/
private theorem targetBlockUnitary_mul {n : ℕ} (target : Fin n)
    (F G : TargetRest n target → U2) :
    targetBlockUnitary target F * targetBlockUnitary target G =
      targetBlockUnitary target (fun rest => F rest * G rest) := by
  unfold targetBlockUnitary
  rw [← UMat.reindex_mul]
  congr 1
  apply Subtype.ext
  change Matrix.blockDiagonal (fun rest => (F rest : Matrix (Fin 2) (Fin 2) ℂ)) *
      Matrix.blockDiagonal (fun rest => (G rest : Matrix (Fin 2) (Fin 2) ℂ)) =
    Matrix.blockDiagonal (fun rest =>
      (F rest : Matrix (Fin 2) (Fin 2) ℂ) *
        (G rest : Matrix (Fin 2) (Fin 2) ℂ))
  exact (Matrix.blockDiagonal_mul _ _).symm

/-- Pointwise equal block families define the same target-block unitary. -/
private theorem targetBlockUnitary_congr {n : ℕ} (target : Fin n)
    {F G : TargetRest n target → U2} (h : ∀ rest, F rest = G rest) :
    targetBlockUnitary target F = targetBlockUnitary target G := by
  have hFG : F = G := funext h
  rw [hFG]

/-- Boolean-indexed entries of the control phase gate. -/
private theorem phaseOnControl_bool_apply (z : Circle) (output input : Bool) :
    phaseOnControl z (boolFinEquiv output) (boolFinEquiv input) =
      if output = input then (if input then (z : ℂ) else 1) else 0 := by
  cases output <;> cases input <;> simp

/-- Boolean-indexed entries of a scalar phase. -/
private theorem scalarPhase_bool_apply (z : Circle) (output input : Bool) :
    scalarPhase z (boolFinEquiv output) (boolFinEquiv input) =
      if output = input then (z : ℂ) else 0 := by
  cases output <;> cases input <;> simp [scalarPhase, circleDiagonal]

/-- A phase on the control wire is a conditional scalar block on another target wire. -/
private theorem phaseOnControl_as_targetBlock {n : ℕ}
    (control target : Fin n) (hne : control ≠ target) (z : Circle) :
    targetBlockUnitary control (fun _ => phaseOnControl z) =
      targetBlockUnitary target (fun rest =>
        if rest ⟨control, hne⟩ then scalarPhase z else 1) := by
  apply Matrix.UnitaryGroup.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [targetBlockUnitary_apply, targetBlockUnitary_apply]
    simp only [basisTargetEquiv_fst, basisTargetEquiv_snd_apply]
    by_cases hxcontrol : x control = true
    · simp [hxcontrol, scalarPhase_bool_apply]
    · have hxcontrol' : x control = false := Bool.eq_false_of_not_eq_true hxcontrol
      simp [hxcontrol']
  · have hleft :
        targetBlockUnitary control (fun _ => phaseOnControl z) x y = 0 := by
      rw [targetBlockUnitary_apply]
      by_cases hrest :
          (basisTargetEquiv control x).2 = (basisTargetEquiv control y).2
      · rw [if_pos hrest]
        have hbit : x control ≠ y control := by
          intro hbit
          apply hxy
          apply (basisTargetEquiv control).injective
          apply Prod.ext
          · simp [hbit]
          · exact hrest
        simp only [basisTargetEquiv_fst, phaseOnControl_bool_apply, if_neg hbit]
      · rw [if_neg hrest]
    have hright :
        targetBlockUnitary target (fun rest =>
          if rest ⟨control, hne⟩ then scalarPhase z else 1) x y = 0 := by
      rw [targetBlockUnitary_apply]
      by_cases hrest :
          (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2
      · rw [if_pos hrest]
        have hbit : x target ≠ y target := by
          intro hbit
          apply hxy
          apply (basisTargetEquiv target).injective
          apply Prod.ext
          · simp [hbit]
          · exact hrest
        simp only [basisTargetEquiv_fst, basisTargetEquiv_snd_apply]
        by_cases hxcontrol : x control = true
        · simp [hxcontrol, scalarPhase_bool_apply, hbit]
        · have hxcontrol' : x control = false := Bool.eq_false_of_not_eq_true hxcontrol
          simp [hxcontrol', (boolFinEquiv).apply_eq_iff_eq, hbit]
      · rw [if_neg hrest]
    rw [hleft, hright]

/-! ## The compiled controlled-unitary circuit -/

/-- The block family for a positive one-control application of `U`. -/
def controlledUFamily {n : ℕ} (control target : Fin n)
    (hne : control ≠ target) (U : U2) : TargetRest n target → U2 :=
  fun rest => if rest ⟨control, hne⟩ then U else 1

/-- A one-positive-control MCU denotes the expected two-block family. -/
theorem denoteMCU_controlled_eq_targetBlock {n : ℕ}
    (control target : Fin n) (hne : control ≠ target) (U : U2) :
    denoteMCU (MCU.controlled control target hne true U) =
      targetBlockUnitary target (controlledUFamily control target hne U) := by
  unfold denoteMCU controlledUFamily
  apply targetBlockUnitary_congr
  intro rest
  simp [MCU.controlsSatisfied, MCU.controlled, targetRestValue, hne]

/-- Compile a singly controlled `U(2)` gate into three target gates, two CNOTs,
and one phase gate on the control wire. -/
noncomputable def compileControlledU {n : ℕ}
    (control target : Fin n) (hne : control ≠ target) (U : U2) : U2Circuit n :=
  [.single target (controlledUC U),
   .cnot control target hne,
   .single target (controlledUB U),
   .cnot control target hne,
   .single target (controlledUA U),
   .single control (phaseOnControl (controlledUPhase U))]

/-- The scalar phase followed by the `A-X-B-X-C` product is exactly `U`. -/
private theorem scalarPhase_mul_controlledU_product (U : U2) :
    scalarPhase (controlledUPhase U) *
        (controlledUA U * pauliX * controlledUB U * pauliX * controlledUC U) = U := by
  rw [scalarPhase_mul]
  apply Subtype.ext
  exact (controlledU_decomposition U).symm

/-- The two-CNOT circuit exactly denotes the corresponding positive one-control MCU. -/
theorem compileControlledU_correct {n : ℕ}
    (control target : Fin n) (hne : control ≠ target) (U : U2) :
    denoteU2Circuit (compileControlledU control target hne U) =
      denoteMCU (MCU.controlled control target hne true U) := by
  rw [denoteMCU_controlled_eq_targetBlock]
  simp only [compileControlledU, denoteU2Circuit_cons, denoteU2Circuit_nil,
    denoteU2Gate_single, denoteU2Gate_cnot, one_mul]
  rw [phaseOnControl_as_targetBlock control target hne (controlledUPhase U)]
  unfold denoteCNOT
  simp only [targetBlockUnitary_mul]
  apply targetBlockUnitary_congr
  intro rest
  by_cases hcontrol : rest ⟨control, hne⟩ = true
  · simp [controlledUFamily, hcontrol]
    simpa only [mul_assoc] using scalarPhase_mul_controlledU_product U
  · simp [controlledUFamily, hcontrol]
    simpa only [mul_assoc] using controlledUA_mul_controlledUB_mul_controlledUC U

/-- The compiled circuit is the target-block family selected by the control bit. -/
theorem compileControlledU_correct_targetBlock {n : ℕ}
    (control target : Fin n) (hne : control ≠ target) (U : U2) :
    denoteU2Circuit (compileControlledU control target hne U) =
      targetBlockUnitary target (controlledUFamily control target hne U) := by
  calc
    denoteU2Circuit (compileControlledU control target hne U) =
        denoteMCU (MCU.controlled control target hne true U) :=
      compileControlledU_correct control target hne U
    _ = targetBlockUnitary target (controlledUFamily control target hne U) :=
      denoteMCU_controlled_eq_targetBlock control target hne U

end QuantumCircuit
