import QuantumCircuit.Circuit.CliffordT
import QuantumCircuit.Circuit.Rotations

/-!
# Exact algebra for the Clifford+T density witness

This module checks the concrete `H`/`T` word used to obtain an irrational
single-qubit rotation.  It also records elementary `x`-rotation identities
used to turn density on one rotation axis into density on a transverse axis.
-/

namespace QuantumCircuit

open scoped Matrix

/-- The real off-diagonal coordinate of the normalized hard gate. -/
noncomputable def hardX : ℝ := (2 - Real.sqrt 2) / 4

/-- The imaginary diagonal coordinate of the normalized hard gate. -/
noncomputable def hardY : ℝ := (1 + 2 * Real.sqrt 2) / 4

/-- The phase which normalizes `hardUnitary` to determinant one. -/
noncomputable def hardPhase : Circle := Circle.exp (Real.pi / 4)

/-- A concrete Clifford+T unitary with an irrational projective angle.

In chronological circuit order this is represented by five copies of `T,H`,
followed by five copies of `T`.
-/
noncomputable def hardUnitary : U2 :=
  tGate ^ 5 * (hadamard * tGate) ^ 5

/-- The chronological generator sequence whose denotation is `hardUnitary`.

This matrix-level sequence lets gate-language modules connect their own
`H`/`T` syntax to the algebraic witness without duplicating the order check.
-/
noncomputable def hardGeneratorSequence : List U2 :=
  [tGate, hadamard, tGate, hadamard, tGate, hadamard, tGate, hadamard,
    tGate, hadamard, tGate, tGate, tGate, tGate, tGate]

/-- The explicit chronological sequence has the advertised matrix product. -/
theorem chronologicalProduct_hardGeneratorSequence :
    chronologicalProduct hardGeneratorSequence = hardUnitary := by
  simp [hardGeneratorSequence, hardUnitary, chronologicalProduct, pow_succ,
    mul_assoc]

/-- The determinant-one normalization of `hardUnitary`. -/
noncomputable def hardV : U2 :=
  circleToUnitary hardPhase • hardUnitary

private theorem inv_sqrt_two :
    (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

private theorem sqrt_two_pow_succ_succ (n : ℕ) :
    Real.sqrt 2 ^ n.succ.succ = 2 * Real.sqrt 2 ^ n := by
  rw [pow_succ, pow_succ]
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ring_nf at hs ⊢
  rw [hs]
  ring

private theorem sqrt_two_pow_two : Real.sqrt 2 ^ 2 = 2 := by
  calc
    Real.sqrt 2 ^ 2 = 2 * Real.sqrt 2 ^ 0 :=
      sqrt_two_pow_succ_succ 0
    _ = 2 := by norm_num

private theorem sqrt_two_pow_three :
    Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 ^ 1 :=
      sqrt_two_pow_succ_succ 1
    _ = 2 * Real.sqrt 2 := by rw [pow_one]

private theorem sqrt_two_pow_four : Real.sqrt 2 ^ 4 = 4 := by
  calc
    Real.sqrt 2 ^ 4 = 2 * Real.sqrt 2 ^ 2 :=
      sqrt_two_pow_succ_succ 2
    _ = 4 := by rw [sqrt_two_pow_two]; norm_num

private theorem sqrt_two_pow_five :
    Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 5 = 2 * Real.sqrt 2 ^ 3 :=
      sqrt_two_pow_succ_succ 3
    _ = 4 * Real.sqrt 2 := by rw [sqrt_two_pow_three]; ring

private theorem sqrt_two_pow_six : Real.sqrt 2 ^ 6 = 8 := by
  calc
    Real.sqrt 2 ^ 6 = 2 * Real.sqrt 2 ^ 4 :=
      sqrt_two_pow_succ_succ 4
    _ = 8 := by rw [sqrt_two_pow_four]; norm_num

private theorem sqrt_two_pow_seven :
    Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 7 = 2 * Real.sqrt 2 ^ 5 :=
      sqrt_two_pow_succ_succ 5
    _ = 8 * Real.sqrt 2 := by rw [sqrt_two_pow_five]; ring

private theorem sqrt_two_pow_eight : Real.sqrt 2 ^ 8 = 16 := by
  calc
    Real.sqrt 2 ^ 8 = 2 * Real.sqrt 2 ^ 6 :=
      sqrt_two_pow_succ_succ 6
    _ = 16 := by rw [sqrt_two_pow_six]; norm_num

private theorem sqrt_two_pow_nine :
    Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 9 = 2 * Real.sqrt 2 ^ 7 :=
      sqrt_two_pow_succ_succ 7
    _ = 16 * Real.sqrt 2 := by rw [sqrt_two_pow_seven]; ring

private theorem sqrt_two_pow_ten : Real.sqrt 2 ^ 10 = 32 := by
  calc
    Real.sqrt 2 ^ 10 = 2 * Real.sqrt 2 ^ 8 :=
      sqrt_two_pow_succ_succ 8
    _ = 32 := by rw [sqrt_two_pow_eight]; norm_num

private theorem sqrt_two_pow_eleven :
    Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 11 = 2 * Real.sqrt 2 ^ 9 :=
      sqrt_two_pow_succ_succ 9
    _ = 32 * Real.sqrt 2 := by rw [sqrt_two_pow_nine]; ring

private theorem sqrt_two_pow_twelve : Real.sqrt 2 ^ 12 = 64 := by
  calc
    Real.sqrt 2 ^ 12 = 2 * Real.sqrt 2 ^ 10 :=
      sqrt_two_pow_succ_succ 10
    _ = 64 := by rw [sqrt_two_pow_ten]; norm_num

private theorem sqrt_two_pow_thirteen :
    Real.sqrt 2 ^ 13 = 64 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 13 = 2 * Real.sqrt 2 ^ 11 :=
      sqrt_two_pow_succ_succ 11
    _ = 64 * Real.sqrt 2 := by rw [sqrt_two_pow_eleven]; ring

private theorem sqrt_two_pow_fourteen : Real.sqrt 2 ^ 14 = 128 := by
  calc
    Real.sqrt 2 ^ 14 = 2 * Real.sqrt 2 ^ 12 :=
      sqrt_two_pow_succ_succ 12
    _ = 128 := by rw [sqrt_two_pow_twelve]; norm_num

private theorem sqrt_two_pow_fifteen :
    Real.sqrt 2 ^ 15 = 128 * Real.sqrt 2 := by
  calc
    Real.sqrt 2 ^ 15 = 2 * Real.sqrt 2 ^ 13 :=
      sqrt_two_pow_succ_succ 13
    _ = 128 * Real.sqrt 2 := by rw [sqrt_two_pow_thirteen]; ring

private theorem sqrt_two_pow_sixteen : Real.sqrt 2 ^ 16 = 256 := by
  calc
    Real.sqrt 2 ^ 16 = 2 * Real.sqrt 2 ^ 14 :=
      sqrt_two_pow_succ_succ 14
    _ = 256 := by rw [sqrt_two_pow_fourteen]; norm_num

private theorem exp_pi_div_four :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

set_option maxHeartbeats 1000000 in
/-- Exact matrix of the determinant-one hard gate. -/
theorem coe_hardV :
    (hardV : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((1 / 4 : ℝ) : ℂ) + (hardY : ℂ) * Complex.I,
          -(hardX : ℂ);
         (hardX : ℂ),
          ((1 / 4 : ℝ) : ℂ) - (hardY : ℂ) * Complex.I] := by
  change
    ((hardPhase : ℂ) •
        (((tGate : Matrix (Fin 2) (Fin 2) ℂ) ^ 5) *
          ((((hadamard : Matrix (Fin 2) (Fin 2) ℂ) *
            (tGate : Matrix (Fin 2) (Fin 2) ℂ)) ^ 5)))) = _
  rw [coe_tGate, coe_hadamard]
  rw [exp_pi_div_four]
  rw [show (hardPhase : ℂ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I by
      exact exp_pi_div_four]
  rw [inv_sqrt_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [Matrix.smul_apply, pow_succ, pow_zero,
      Matrix.one_fin_two, hardX, hardY] <;>
    ring_nf
  all_goals
    simp only [sqrt_two_pow_six, sqrt_two_pow_seven,
      sqrt_two_pow_eight, sqrt_two_pow_nine, sqrt_two_pow_ten,
      sqrt_two_pow_eleven, sqrt_two_pow_twelve, sqrt_two_pow_thirteen,
      sqrt_two_pow_fourteen, sqrt_two_pow_fifteen,
      sqrt_two_pow_sixteen]
    ring

/-- The non-real coordinates of the hard gate lie on the expected sphere. -/
theorem hardX_sq_add_hardY_sq :
    hardX ^ 2 + hardY ^ 2 = 15 / 16 := by
  dsimp [hardX, hardY]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The hard gate has trace `1/2`. -/
theorem hardV_trace :
    Matrix.trace (hardV : Matrix (Fin 2) (Fin 2) ℂ) = (1 / 2 : ℂ) := by
  rw [coe_hardV, Matrix.trace_fin_two]
  simp
  ring

/-- Its half-trace, hence the cosine of its projective rotation half-angle, is
`1/4`. -/
theorem hardV_half_trace :
    Matrix.trace (hardV : Matrix (Fin 2) (Fin 2) ℂ) / 2 = (1 / 4 : ℂ) := by
  rw [hardV_trace]
  norm_num

/-- The chosen phase makes the hard gate special unitary. -/
theorem hardV_det :
    Matrix.det (hardV : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [coe_hardV, Matrix.det_fin_two]
  dsimp [hardX, hardY]
  push_cast
  ring_nf
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [hs]
  norm_num

/-- The normalized hard gate remains unitary. -/
theorem hardV_mem_unitaryGroup :
    (hardV : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  hardV.property

/-- Rotation about the `x` axis, obtained by conjugating `Rz` by Hadamard. -/
noncomputable def rx (θ : ℝ) : U2 :=
  hadamard * rz θ * hadamard

/-- Matrix form of `Rx` in the fixed rotation convention. -/
theorem coe_rx (θ : ℝ) :
    (rx θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ),
          -(Real.sin (θ / 2) : ℂ) * Complex.I;
         -(Real.sin (θ / 2) : ℂ) * Complex.I,
          (Real.cos (θ / 2) : ℂ)] := by
  change
    (((hadamard : Matrix (Fin 2) (Fin 2) ℂ) *
        (rz θ : Matrix (Fin 2) (Fin 2) ℂ)) *
      (hadamard : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [coe_hadamard, coe_rz, Matrix.mul_fin_two, Matrix.mul_fin_two,
    inv_sqrt_two]
  rw [show -θ / 2 = -(θ / 2) by ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    ring_nf <;>
    rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by
      exact_mod_cast (show Real.sqrt 2 ^ 2 = 2 by
        simpa only [pow_zero, mul_one] using
          sqrt_two_pow_succ_succ 0)] <;>
    ring

@[simp]
theorem rx_zero : rx 0 = 1 := by
  apply Subtype.ext
  change
    (rx 0 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [coe_rx, Matrix.one_fin_two]
  norm_num

/-- `x` rotations add their angles. -/
theorem rx_add (θ φ : ℝ) : rx (θ + φ) = rx θ * rx φ := by
  rw [rx, rx, rx, rz_add]
  rw [mul_assoc (hadamard * rz θ) hadamard
      (hadamard * rz φ * hadamard),
    mul_assoc hadamard (rz φ) hadamard,
    ← mul_assoc hadamard hadamard (rz φ * hadamard),
    hadamard_mul_self, one_mul]
  simp only [mul_assoc]

/-- Negating an `x`-rotation angle gives the inverse. -/
@[simp]
theorem rx_inv (θ : ℝ) : (rx θ)⁻¹ = rx (-θ) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← rx_add]
  rw [neg_add_cancel, rx_zero]

/-- Rotations about the same `x` axis commute. -/
theorem rx_commute (θ φ : ℝ) : rx θ * rx φ = rx φ * rx θ := by
  rw [← rx_add, ← rx_add, add_comm]

/-- Conjugation by a positive quarter-turn about `x` maps the `z` axis to the
negative `y` axis. -/
theorem rx_pi_div_two_conj_rz (θ : ℝ) :
    rx (Real.pi / 2) * rz θ * rx (-(Real.pi / 2)) = ry (-θ) := by
  apply Subtype.ext
  change
    (((rx (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (rz θ : Matrix (Fin 2) (Fin 2) ℂ)) *
      (rx (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ)) =
      (ry (-θ) : Matrix (Fin 2) (Fin 2) ℂ)
  rw [coe_rx, coe_rz, coe_rx, coe_ry, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    show (-(Real.pi / 2)) / 2 = -(Real.pi / 4) by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_neg,
    Real.sin_neg, show (-θ) / 2 = -(θ / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_three] <;>
    ring_nf <;>
    rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by
      exact_mod_cast (show Real.sqrt 2 ^ 2 = 2 by
        simpa only [pow_zero, mul_one] using
          sqrt_two_pow_succ_succ 0)] <;>
    ring

/-- A Clifford `H-S-H` word realizes the `x` quarter-turn projectively.

The explicit witness is the global phase `exp (-π/4)`.
-/
theorem phaseEq_rx_pi_div_two_hsh :
    PhaseEq (rx (Real.pi / 2)) (hadamard * sGate * hadamard) := by
  refine ⟨Circle.exp (-(Real.pi / 4)), ?_⟩
  change
    (rx (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Circle.exp (-(Real.pi / 4)) : Circle) : ℂ) •
        (((hadamard : Matrix (Fin 2) (Fin 2) ℂ) *
          (sGate : Matrix (Fin 2) (Fin 2) ℂ)) *
          (hadamard : Matrix (Fin 2) (Fin 2) ℂ))
  rw [coe_rx, coe_hadamard, coe_sGate, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Circle.coe_exp,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, inv_sqrt_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring_nf <;>
    rw [show (Real.sqrt 2 : ℂ) ^ 3 =
        2 * (Real.sqrt 2 : ℂ) by
      exact_mod_cast (show Real.sqrt 2 ^ 3 =
          2 * Real.sqrt 2 by
        simpa only [pow_one] using sqrt_two_pow_succ_succ 1)] <;>
    ring

/-! ## Axis and angle of the hard gate -/

/-- Half of the projective rotation angle of `hardV`. -/
noncomputable def hardAlpha : ℝ :=
  Real.arccos (1 / 4)

/-- The half-angle has cosine `1/4`. -/
theorem hardAlpha_cos :
    Real.cos hardAlpha = 1 / 4 := by
  exact Real.cos_arccos (by norm_num) (by norm_num)

/-- The square of the corresponding sine is `15/16`. -/
theorem hardAlpha_sin_sq :
    Real.sin hardAlpha ^ 2 = 15 / 16 := by
  rw [hardAlpha, Real.sin_arccos, Real.sq_sqrt]
  · norm_num
  · norm_num

/-- The sine of the chosen half-angle is strictly positive. -/
theorem hardAlpha_sin_pos : 0 < Real.sin hardAlpha := by
  rw [hardAlpha, Real.sin_arccos]
  positivity

private theorem hardAxis_sq :
    (-hardY / Real.sin hardAlpha) ^ 2 +
      (-hardX / Real.sin hardAlpha) ^ 2 = 1 := by
  have hsne : Real.sin hardAlpha ≠ 0 := hardAlpha_sin_pos.ne'
  field_simp
  nlinarith [hardX_sq_add_hardY_sq, hardAlpha_sin_sq]

/-- The unit complex number encoding the `yz`-plane axis angle of `hardV`. -/
noncomputable def hardAxisPhase : Circle :=
  ⟨((-hardY / Real.sin hardAlpha : ℝ) : ℂ) +
      ((-hardX / Real.sin hardAlpha : ℝ) : ℂ) * Complex.I, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def, Complex.normSq_add_mul_I, hardAxis_sq]
    norm_num⟩

/-- An `x`-rotation angle which carries the `z` axis to the axis of `hardV`. -/
noncomputable def hardBeta : ℝ :=
  Complex.arg (hardAxisPhase : ℂ)

/-- Cosine of the chosen axis angle. -/
theorem hardBeta_cos :
    Real.cos hardBeta = -hardY / Real.sin hardAlpha := by
  have h := congrArg ((↑) : Circle → ℂ) (Circle.exp_arg hardAxisPhase)
  change
    Complex.exp ((hardBeta : ℝ) * Complex.I) =
      ((-hardY / Real.sin hardAlpha : ℝ) : ℂ) +
        ((-hardX / Real.sin hardAlpha : ℝ) : ℂ) * Complex.I at h
  rw [Complex.exp_ofReal_mul_I] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, add_zero] at hre
  exact hre

/-- Sine of the chosen axis angle. -/
theorem hardBeta_sin :
    Real.sin hardBeta = -hardX / Real.sin hardAlpha := by
  have h := congrArg ((↑) : Circle → ℂ) (Circle.exp_arg hardAxisPhase)
  change
    Complex.exp ((hardBeta : ℝ) * Complex.I) =
      ((-hardY / Real.sin hardAlpha : ℝ) : ℂ) +
        ((-hardX / Real.sin hardAlpha : ℝ) : ℂ) * Complex.I at h
  rw [Complex.exp_ofReal_mul_I] at h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    zero_add, add_zero] at him
  exact him

/-- The change of axis which diagonalizes `hardV`. -/
noncomputable def hardQ : U2 :=
  rx hardBeta

/-- The explicit hard gate is a conjugate of a `z` rotation through
`2 * hardAlpha`. -/
theorem hardV_eq_hardQ_conj_rz :
    hardV = hardQ * rz (2 * hardAlpha) * hardQ⁻¹ := by
  rw [hardQ, rx_inv]
  apply Subtype.ext
  change
    (hardV : Matrix (Fin 2) (Fin 2) ℂ) =
      (((rx hardBeta : U2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (rz (2 * hardAlpha) : Matrix (Fin 2) (Fin 2) ℂ)) *
        (rx (-hardBeta) : Matrix (Fin 2) (Fin 2) ℂ)
  rw [coe_hardV, coe_rx, coe_rz, coe_rx, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  rw [show (2 * hardAlpha) / 2 = hardAlpha by ring,
    show -(2 * hardAlpha) / 2 = -hardAlpha by ring,
    show (-hardBeta) / 2 = -(hardBeta / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, hardAlpha_cos]
  have hhalf := Real.cos_sq_add_sin_sq (hardBeta / 2)
  have hsne : Real.sin hardAlpha ≠ 0 := hardAlpha_sin_pos.ne'
  have hdoubleCos :
      Real.cos hardBeta =
        Real.cos (hardBeta / 2) ^ 2 - Real.sin (hardBeta / 2) ^ 2 := by
    rw [show hardBeta = hardBeta / 2 + hardBeta / 2 by ring,
      Real.cos_add]
    ring_nf
  have hdoubleSin :
      Real.sin hardBeta =
        2 * Real.sin (hardBeta / 2) * Real.cos (hardBeta / 2) := by
    rw [show hardBeta = hardBeta / 2 + hardBeta / 2 by ring,
      Real.sin_add]
    ring_nf
  have hcomplexHalf :
      (hardBeta : ℂ) * (1 / 2) = ((hardBeta / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hbcosMul :
      Real.cos hardBeta * Real.sin hardAlpha = -hardY :=
    (eq_div_iff hsne).mp hardBeta_cos
  have hbsinMul :
      Real.sin hardBeta * Real.sin hardAlpha = -hardX :=
    (eq_div_iff hsne).mp hardBeta_sin
  rw [hdoubleCos] at hbcosMul
  rw [hdoubleSin] at hbsinMul
  ring_nf at hhalf hbcosMul hbsinMul
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    ring_nf <;>
    simp_rw [hcomplexHalf, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] <;>
    simp only [Complex.I_sq, Complex.I_pow_three] <;>
    apply Complex.ext <;>
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.one_im, neg_zero, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero] <;>
    norm_num <;>
    ring_nf <;>
    nlinarith [hhalf, hbcosMul, hbsinMul]

end QuantumCircuit
