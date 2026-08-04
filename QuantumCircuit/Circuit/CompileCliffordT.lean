import QuantumCircuit.Approximation
import QuantumCircuit.Circuit.ApproximationEmbedding
import QuantumCircuit.Circuit.CliffordTDensity
import QuantumCircuit.Circuit.CompileRotation

/-!
# Error-budgeted compilation from rotations to Clifford+T

This module is the gate-by-gate compiler pass from chronological
`Rz`/`Ry`/CNOT circuits to chronological `H`/`T`/CNOT circuits.  It uses only
the public one-qubit density interface from `CliffordTDensity`: the rest of
the compiler is independent of how an approximating `H`/`T` word is found.

For an input circuit of length `m` and requested tolerance `ε > 0`, every
input gate receives the uniform local tolerance

`δ = ε / (m + 1)`.

CNOT is copied exactly.  Counting it against the uniform budget nevertheless
keeps the induction uniform, and `m * δ < ε` leaves the strict slack required
by `ApproxPhaseEq`.
-/

namespace QuantumCircuit

/-! ## Semantics of placing a one-qubit word on a wire -/

/-- Placing an `H`/`T` word on one wire embeds its one-qubit denotation on
that wire. -/
theorem denoteHTWord_onWire {n : ℕ} (word : HTWord) (target : Fin n) :
    denoteCliffordTCircuit (word.onWire target) =
      targetBlockUnitary target (fun _ => denoteHTWord word) := by
  induction word with
  | nil =>
      simp only [HTWord.onWire_nil, denoteCliffordTCircuit_nil,
        denoteHTWord_nil]
      have hblocks :
          blockDiagonalUnitary
              (fun _ : TargetRest n target => (1 : U2)) =
            1 := by
        apply Subtype.ext
        exact Matrix.blockDiagonal_one
      rw [targetBlockUnitary, hblocks, UMat.reindex_one]
  | cons gate word ih =>
      cases gate with
      | h =>
          simp only [HTWord.onWire_cons_h, denoteCliffordTCircuit_cons,
            denoteCliffordTGate_h, denoteHTWord_cons, denoteHTGate, ih]
          rw [← targetBlockUnitary_mul]
      | t =>
          simp only [HTWord.onWire_cons_t, denoteCliffordTCircuit_cons,
            denoteCliffordTGate_t, denoteHTWord_cons, denoteHTGate, ih]
          rw [← targetBlockUnitary_mul]

/-! ## Selecting the local one-qubit approximation -/

/-- A classically selected `H`/`T` word approximating a one-qubit unitary.

The compiler deliberately exposes no details of this selector.  A future
constructive synthesis algorithm can replace the density witness without
changing any circuit-level proof below.
-/
noncomputable def approximateHTWord (U : U2) (δ : ℝ) (hδ : 0 < δ) :
    HTWord :=
  Classical.choose (exists_htWord_approx U hδ)

/-- Correctness of the selected one-qubit `H`/`T` word. -/
theorem approximateHTWord_correct (U : U2) (δ : ℝ) (hδ : 0 < δ) :
    ApproxPhaseEq δ (denoteHTWord (approximateHTWord U δ hδ)) U :=
  Classical.choose_spec (exists_htWord_approx U hδ)

/-! ## Gate compilation -/

/-- Compile one rotation-language primitive at positive local tolerance `δ`.

Rotations are approximated by an `H`/`T` word on the same target.  CNOT is
copied exactly.
-/
noncomputable def compileRotationGateToCliffordT {n : ℕ}
    (gate : RotationGate n) (δ : ℝ) (hδ : 0 < δ) :
    CliffordTCircuit n :=
  match gate with
  | .rz target angle =>
      (approximateHTWord (rz angle) δ hδ).onWire target
  | .ry target angle =>
      (approximateHTWord (ry angle) δ hδ).onWire target
  | .cnot control target h => [.cnot control target h]

/-- One compiled rotation-language primitive is within its local budget. -/
theorem compileRotationGateToCliffordT_correct {n : ℕ}
    (gate : RotationGate n) (δ : ℝ) (hδ : 0 < δ) :
    ApproxPhaseEq δ
      (denoteCliffordTCircuit
        (compileRotationGateToCliffordT gate δ hδ))
      (denoteRotationGate gate) := by
  cases gate with
  | rz target angle =>
      rw [compileRotationGateToCliffordT, denoteHTWord_onWire,
        denoteRotationGate_rz]
      exact (approximateHTWord_correct (rz angle) δ hδ).targetBlockUnitary
        target
  | ry target angle =>
      rw [compileRotationGateToCliffordT, denoteHTWord_onWire,
        denoteRotationGate_ry]
      exact (approximateHTWord_correct (ry angle) δ hδ).targetBlockUnitary
        target
  | cnot control target h =>
      simp only [compileRotationGateToCliffordT,
        denoteCliffordTCircuit_cons, denoteCliffordTCircuit_nil,
        denoteCliffordTGate_cnot, denoteRotationGate_cnot, one_mul]
      exact ApproxPhaseEq.refl _ hδ

/-! ## Circuit compilation with an explicit uniform local budget -/

/-- Compile every input gate using the same positive local tolerance. -/
noncomputable def compileRotationCircuitToCliffordTWithBudget {n : ℕ}
    (circuit : RotationCircuit n) (δ : ℝ) (hδ : 0 < δ) :
    CliffordTCircuit n :=
  circuit.flatMap fun gate =>
    compileRotationGateToCliffordT gate δ hδ

/-- Expanding a chronological input `cons` appends the compiled first gate
before the compiled tail. -/
theorem compileRotationCircuitToCliffordTWithBudget_cons {n : ℕ}
    (gate : RotationGate n) (circuit : RotationCircuit n)
    (δ : ℝ) (hδ : 0 < δ) :
    compileRotationCircuitToCliffordTWithBudget (gate :: circuit) δ hδ =
      compileRotationGateToCliffordT gate δ hδ ++
        compileRotationCircuitToCliffordTWithBudget circuit δ hδ :=
  rfl

/-- Uniform local error bounds telescope to any strict global budget larger
than `circuit.length * δ`. -/
theorem compileRotationCircuitToCliffordTWithBudget_correct {n : ℕ}
    (circuit : RotationCircuit n) (δ : ℝ) (hδ : 0 < δ)
    {ε : ℝ} (hbudget : (circuit.length : ℝ) * δ < ε) :
    ApproxPhaseEq ε
      (denoteCliffordTCircuit
        (compileRotationCircuitToCliffordTWithBudget circuit δ hδ))
      (denoteRotationCircuit circuit) := by
  induction circuit generalizing ε with
  | nil =>
      simp only [compileRotationCircuitToCliffordTWithBudget,
        List.flatMap_nil, denoteCliffordTCircuit_nil,
        denoteRotationCircuit_nil, List.length_nil, Nat.cast_zero,
        zero_mul] at hbudget ⊢
      exact ApproxPhaseEq.refl _ hbudget
  | cons gate circuit ih =>
      have htailBudget : (circuit.length : ℝ) * δ < ε - δ := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hbudget
        nlinarith
      have htail :
          ApproxPhaseEq (ε - δ)
            (denoteCliffordTCircuit
              (compileRotationCircuitToCliffordTWithBudget circuit δ hδ))
            (denoteRotationCircuit circuit) :=
        ih htailBudget
      rw [compileRotationCircuitToCliffordTWithBudget_cons,
        denoteCliffordTCircuit_append, denoteRotationCircuit_cons]
      simpa only [sub_add_cancel] using
        htail.mul (compileRotationGateToCliffordT_correct gate δ hδ)

/-! ## Public compiler using the global requested tolerance -/

/-- The uniform local tolerance used for a complete input circuit. -/
noncomputable def rotationCircuitLocalTolerance {n : ℕ}
    (circuit : RotationCircuit n) (ε : ℝ) : ℝ :=
  ε / ((circuit.length : ℝ) + 1)

/-- The local tolerance is positive whenever the requested global tolerance
is positive. -/
theorem rotationCircuitLocalTolerance_pos {n : ℕ}
    (circuit : RotationCircuit n) {ε : ℝ} (hε : 0 < ε) :
    0 < rotationCircuitLocalTolerance circuit ε := by
  exact div_pos hε (by positivity)

/-- Compile a complete rotation circuit to Clifford+T at global tolerance
`ε > 0`. -/
noncomputable def compileRotationCircuitToCliffordT {n : ℕ}
    (circuit : RotationCircuit n) (ε : ℝ) (hε : 0 < ε) :
    CliffordTCircuit n :=
  compileRotationCircuitToCliffordTWithBudget circuit
    (rotationCircuitLocalTolerance circuit ε)
    (rotationCircuitLocalTolerance_pos circuit hε)

/-- The uniform local budgets leave strict slack below the global requested
tolerance. -/
theorem rotationCircuitLocalTolerance_budget {n : ℕ}
    (circuit : RotationCircuit n) {ε : ℝ} (hε : 0 < ε) :
    (circuit.length : ℝ) * rotationCircuitLocalTolerance circuit ε < ε := by
  let m : ℝ := circuit.length
  have hm : 0 ≤ m := by positivity
  have hm1 : 0 < m + 1 := by positivity
  rw [rotationCircuitLocalTolerance]
  change m * (ε / (m + 1)) < ε
  rw [show m * (ε / (m + 1)) = (m * ε) / (m + 1) by ring]
  rw [div_lt_iff₀ hm1]
  nlinarith

/-- Correctness of the error-budgeted rotation-to-Clifford+T compiler. -/
theorem compileRotationCircuitToCliffordT_correct {n : ℕ}
    (circuit : RotationCircuit n) (ε : ℝ) (hε : 0 < ε) :
    ApproxPhaseEq ε
      (denoteCliffordTCircuit
        (compileRotationCircuitToCliffordT circuit ε hε))
      (denoteRotationCircuit circuit) := by
  exact compileRotationCircuitToCliffordTWithBudget_correct circuit
    (rotationCircuitLocalTolerance circuit ε)
    (rotationCircuitLocalTolerance_pos circuit hε)
    (rotationCircuitLocalTolerance_budget circuit hε)

end QuantumCircuit
