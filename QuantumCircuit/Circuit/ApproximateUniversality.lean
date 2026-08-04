import QuantumCircuit.Circuit.CompileCliffordT
import QuantumCircuit.Circuit.Universality

/-!
# Approximate universality of Clifford+T

This module connects exact/projective rotation synthesis with the
error-budgeted Clifford+T compiler.  The result uses only `H`, `T`, and CNOT
on the original wires and approximates the input unitary in the `L²`
operator norm, up to global phase.
-/

namespace QuantumCircuit

/-- Synthesize an `n`-qubit unitary into `H`, `T`, and CNOT at any positive
requested tolerance.

The construction is noncomputable because the current one-qubit density
theorem selects an approximating word classically.
-/
noncomputable def synthesizeCliffordT {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) (ε : ℝ) (hε : 0 < ε) :
    CliffordTCircuit n :=
  compileRotationCircuitToCliffordT (synthesizeRotation hn U) ε hε

/-- Projective operator-norm correctness of top-level Clifford+T synthesis. -/
theorem synthesizeCliffordT_correct_upToPhase {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) (ε : ℝ) (hε : 0 < ε) :
    ApproxPhaseEq ε
      (denoteCliffordTCircuit (synthesizeCliffordT hn U ε hε))
      U := by
  exact
    (compileRotationCircuitToCliffordT_correct
      (synthesizeRotation hn U) ε hε).trans_phaseEq
        (synthesizeRotation_correct_upToPhase hn U)

/-- Every finite-dimensional qubit unitary has a Clifford+T approximation at
every positive tolerance. -/
theorem exists_cliffordT_approximation {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ circuit : CliffordTCircuit n,
      ApproxPhaseEq ε (denoteCliffordTCircuit circuit) U :=
  ⟨synthesizeCliffordT hn U ε hε,
    synthesizeCliffordT_correct_upToPhase hn U ε hε⟩

end QuantumCircuit
