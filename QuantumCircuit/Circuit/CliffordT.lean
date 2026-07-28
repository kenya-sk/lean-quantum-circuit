import QuantumCircuit.Circuit.Semantics

/-!
# Clifford+T gates and their circuit semantics

This module defines the finite `H`, `T`, and CNOT gate language used by the
approximate-synthesis development.  Gate lists are chronological, as in the
other circuit languages: the head of a list acts first and therefore occurs
on the right of the denoting matrix product.
-/

namespace QuantumCircuit

open scoped Matrix

/-! ## The one-qubit generators -/

/-- The Hadamard gate

`H = (1 / √2) [[1, 1], [1, -1]]`.
-/
noncomputable def hadamard : U2 :=
  let a : ℝ := 1 / Real.sqrt 2
  ⟨!![(a : ℂ), (a : ℂ);
       (a : ℂ), -(a : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar :
        star (!![(a : ℂ), (a : ℂ);
                 (a : ℂ), -(a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![(a : ℂ), (a : ℂ);
             (a : ℂ), -(a : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_apply]
    rw [hstar, Matrix.mul_fin_two, Matrix.one_fin_two]
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    have ha : a * a + a * a = 1 := by
      dsimp [a]
      field_simp
      nlinarith
    have haC : (a : ℂ) * a + (a : ℂ) * a = 1 := by
      exact_mod_cast ha
    ext i j
    fin_cases i <;> fin_cases j
    · exact haC
    · norm_num
    · norm_num
    · simpa using haC⟩

/-- The matrix underlying `hadamard` is unitary. -/
theorem hadamard_mem_unitaryGroup :
    (hadamard : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  hadamard.property

/-- The `(0,0)` entry of the Hadamard matrix. -/
@[simp]
theorem hadamard_apply_zero_zero :
    hadamard 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
  rfl

/-- The `(0,1)` entry of the Hadamard matrix. -/
@[simp]
theorem hadamard_apply_zero_one :
    hadamard 0 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
  rfl

/-- The `(1,0)` entry of the Hadamard matrix. -/
@[simp]
theorem hadamard_apply_one_zero :
    hadamard 1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
  rfl

/-- The `(1,1)` entry of the Hadamard matrix. -/
@[simp]
theorem hadamard_apply_one_one :
    hadamard 1 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) :=
  rfl

/-- Matrix form of the Hadamard gate. -/
theorem coe_hadamard :
    (hadamard : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ);
         ((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] :=
  rfl

/-- Hadamard is an involution. -/
@[simp]
theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  apply Subtype.ext
  change
    (hadamard : Matrix (Fin 2) (Fin 2) ℂ) *
        (hadamard : Matrix (Fin 2) (Fin 2) ℂ) =
      1
  rw [coe_hadamard, Matrix.mul_fin_two, Matrix.one_fin_two]
  have ha :
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        1 := by
    exact_mod_cast
      (show (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) +
          (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 by
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
        have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
          Real.mul_self_sqrt (by norm_num)
        field_simp
        nlinarith)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · norm_num
  · norm_num
  · simpa using ha

/-- Squaring Hadamard gives the identity. -/
@[simp]
theorem hadamard_sq : hadamard ^ 2 = 1 := by
  rw [pow_two, hadamard_mul_self]

/-- Hadamard is its own inverse. -/
@[simp]
theorem hadamard_inv : hadamard⁻¹ = hadamard := by
  apply inv_eq_of_mul_eq_one_left
  exact hadamard_mul_self

/-- A diagonal one-qubit unitary with lower-right entry `z`. -/
private def phaseDiagonal (z : Circle) : U2 :=
  ⟨Matrix.diagonal
      ![(1 : ℂ), (z : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one]
    funext i
    fin_cases i
    · norm_num
    · change
        star (z : ℂ) * (z : ℂ) =
          1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero z)]⟩

@[simp]
private theorem phaseDiagonal_one : phaseDiagonal 1 = 1 := by
  apply Subtype.ext
  change Matrix.diagonal ![(1 : ℂ), (1 : ℂ)] = 1
  rw [Matrix.diagonal_eq_one]
  funext i
  fin_cases i <;> rfl

private theorem phaseDiagonal_mul (z w : Circle) :
    phaseDiagonal (z * w) = phaseDiagonal z * phaseDiagonal w := by
  apply Subtype.ext
  change
    Matrix.diagonal ![(1 : ℂ), ((z * w : Circle) : ℂ)] =
      Matrix.diagonal ![(1 : ℂ), (z : ℂ)] *
        Matrix.diagonal ![(1 : ℂ), (w : ℂ)]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem phaseDiagonal_pow (z : Circle) (n : ℕ) :
    phaseDiagonal z ^ n = phaseDiagonal (z ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← phaseDiagonal_mul, pow_succ]

/-- The `T` gate, `diag (1) (exp (iπ/4))`. -/
noncomputable def tGate : U2 :=
  phaseDiagonal (Circle.exp (Real.pi / 4))

/-- The matrix underlying `tGate` is unitary. -/
theorem tGate_mem_unitaryGroup :
    (tGate : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  tGate.property

/-- The `(0,0)` entry of the `T` matrix. -/
@[simp]
theorem tGate_apply_zero_zero : tGate 0 0 = 1 := by
  simp [tGate, phaseDiagonal]

/-- The `(0,1)` entry of the `T` matrix. -/
@[simp]
theorem tGate_apply_zero_one : tGate 0 1 = 0 := by
  simp [tGate, phaseDiagonal]

/-- The `(1,0)` entry of the `T` matrix. -/
@[simp]
theorem tGate_apply_one_zero : tGate 1 0 = 0 := by
  simp [tGate, phaseDiagonal]

/-- The `(1,1)` entry of the `T` matrix. -/
@[simp]
theorem tGate_apply_one_one :
    tGate 1 1 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) :=
  rfl

/-- Matrix form of the `T` gate. -/
theorem coe_tGate :
    (tGate : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(1 : ℂ), 0;
         0, Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Clifford phase gate `S = diag(1, i)`. -/
noncomputable def sGate : U2 :=
  phaseDiagonal (Circle.exp (Real.pi / 2))

/-- Matrix form of the Clifford phase gate. -/
theorem coe_sGate :
    (sGate : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(1 : ℂ), 0;
         0, Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sGate, phaseDiagonal, Complex.exp_pi_div_two_mul_I]

/-- The Pauli `Z` gate `diag(1, -1)`. -/
noncomputable def pauliZ : U2 :=
  phaseDiagonal (-1)

/-- Matrix form of the Pauli `Z` gate. -/
theorem coe_pauliZ :
    (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(1 : ℂ), 0;
         0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, phaseDiagonal]

/-- Two `T` gates give the Clifford phase gate. -/
@[simp]
theorem tGate_pow_two : tGate ^ 2 = sGate := by
  rw [tGate, phaseDiagonal_pow, sGate]
  have hphase :
      Circle.exp (Real.pi / 4) ^ 2 = Circle.exp (Real.pi / 2) := by
    apply Subtype.ext
    change
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 2 =
        Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hphase]

/-- Four `T` gates give Pauli `Z`. -/
@[simp]
theorem tGate_pow_four : tGate ^ 4 = pauliZ := by
  rw [tGate, phaseDiagonal_pow, pauliZ]
  have hphase :
      Circle.exp (Real.pi / 4) ^ 4 = (-1 : Circle) := by
    apply Subtype.ext
    change
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 4 = (-1 : ℂ)
    rw [← Complex.exp_nat_mul]
    have harg :
        ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hphase]

/-- Eight `T` gates give the identity exactly. -/
@[simp]
theorem tGate_pow_eight : tGate ^ 8 = 1 := by
  rw [tGate, phaseDiagonal_pow]
  have hphase : Circle.exp (Real.pi / 4) ^ 8 = 1 := by
    apply Subtype.ext
    change
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 8 = 1
    rw [← Complex.exp_nat_mul]
    have harg :
        ((8 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) =
          (2 : ℂ) * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [hphase, phaseDiagonal_one]

/-- The inverse `T` gate is represented by seven forward `T` gates. -/
@[simp]
theorem tGate_inv : tGate⁻¹ = tGate ^ 7 := by
  apply inv_eq_of_mul_eq_one_left
  simpa [pow_succ] using tGate_pow_eight

/-! ## Finite gate syntax -/

/-- A primitive gate in the finite Clifford+T circuit language. -/
inductive CliffordTGate (n : ℕ) where
  /-- Apply Hadamard to `target`. -/
  | h (target : Fin n)
  /-- Apply `T` to `target`. -/
  | t (target : Fin n)
  /-- Apply CNOT with distinct control and target wires. -/
  | cnot (control target : Fin n) (control_ne_target : control ≠ target)

/-- A Clifford+T circuit, listed from earliest to latest gate. -/
abbrev CliffordTCircuit (n : ℕ) := List (CliffordTGate n)

namespace CliffordTGate

/-- The target wire of a Clifford+T gate. -/
def target : CliffordTGate n → Fin n
  | .h target => target
  | .t target => target
  | .cnot _ target _ => target

/-- The optional control wire; one-qubit gates have none. -/
def control? : CliffordTGate n → Option (Fin n)
  | .h _ => none
  | .t _ => none
  | .cnot control _ _ => some control

@[simp]
theorem target_h (target : Fin n) :
    (CliffordTGate.h target).target = target :=
  rfl

@[simp]
theorem target_t (target : Fin n) :
    (CliffordTGate.t target).target = target :=
  rfl

@[simp]
theorem target_cnot (control target : Fin n) (h : control ≠ target) :
    (CliffordTGate.cnot control target h).target = target :=
  rfl

@[simp]
theorem control?_h (target : Fin n) :
    (CliffordTGate.h target).control? = none :=
  rfl

@[simp]
theorem control?_t (target : Fin n) :
    (CliffordTGate.t target).control? = none :=
  rfl

@[simp]
theorem control?_cnot (control target : Fin n) (h : control ≠ target) :
    (CliffordTGate.cnot control target h).control? = some control :=
  rfl

end CliffordTGate

/-! ## Gate and circuit denotations -/

/-- Matrix denotation of a Clifford+T primitive gate. -/
noncomputable def denoteCliffordTGate {n : ℕ} :
    CliffordTGate n → UMat (Basis n)
  | .h target => targetBlockUnitary target fun _ => hadamard
  | .t target => targetBlockUnitary target fun _ => tGate
  | .cnot control target h => denoteCNOT control target h

/-- Denotation of a Hadamard primitive. -/
@[simp]
theorem denoteCliffordTGate_h {n : ℕ} (target : Fin n) :
    denoteCliffordTGate (.h target) =
      targetBlockUnitary target (fun _ => hadamard) :=
  rfl

/-- Denotation of a `T` primitive. -/
@[simp]
theorem denoteCliffordTGate_t {n : ℕ} (target : Fin n) :
    denoteCliffordTGate (.t target) =
      targetBlockUnitary target (fun _ => tGate) :=
  rfl

/-- Denotation of a CNOT primitive in the Clifford+T language. -/
@[simp]
theorem denoteCliffordTGate_cnot {n : ℕ}
    (control target : Fin n) (h : control ≠ target) :
    denoteCliffordTGate (.cnot control target h) =
      denoteCNOT control target h :=
  rfl

/-- Denotation of a chronological Clifford+T circuit. -/
noncomputable def denoteCliffordTCircuit {n : ℕ}
    (circuit : CliffordTCircuit n) : UMat (Basis n) :=
  chronologicalDenote denoteCliffordTGate circuit

/-- The empty Clifford+T circuit denotes the identity. -/
@[simp]
theorem denoteCliffordTCircuit_nil {n : ℕ} :
    denoteCliffordTCircuit ([] : CliffordTCircuit n) = 1 :=
  rfl

/-- A chronological cons places the first Clifford+T gate on the right. -/
@[simp]
theorem denoteCliffordTCircuit_cons {n : ℕ}
    (gate : CliffordTGate n) (circuit : CliffordTCircuit n) :
    denoteCliffordTCircuit (gate :: circuit) =
      denoteCliffordTCircuit circuit * denoteCliffordTGate gate :=
  rfl

/-- Appending Clifford+T circuits composes the later circuit on the left. -/
theorem denoteCliffordTCircuit_append {n : ℕ}
    (c₁ c₂ : CliffordTCircuit n) :
    denoteCliffordTCircuit (c₁ ++ c₂) =
      denoteCliffordTCircuit c₂ * denoteCliffordTCircuit c₁ :=
  chronologicalDenote_append denoteCliffordTGate c₁ c₂

end QuantumCircuit
