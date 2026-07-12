import QuantumCircuit.Matrix.QubitFactorization
import QuantumCircuit.Circuit.CompileTwoLevel
import QuantumCircuit.Circuit.CompileMCU
import QuantumCircuit.Circuit.CompileRotation

/-!
# Exact and projective universality of the circuit languages

This module connects the verified compiler passes into the three top-level
synthesis functions.  The exact path first factors a unitary into two-level
gates, compiles those gates to intermediate multi-controlled unitaries, and
then eliminates every multi-control without ancillary wires.  Rotation
synthesis is a final gate-by-gate compilation of that exact circuit.

The return types enforce the primitive restrictions: `U2Circuit` contains only
single-qubit `U(2)` gates and CNOT, `RotationCircuit` only `Rz`, `Ry`, and CNOT,
and `RotationPhaseCircuit` additionally permits global phase.
-/

namespace QuantumCircuit

/--
Exactly synthesize an `n`-qubit unitary using arbitrary one-qubit unitaries and
CNOT.  All intermediate MCU gates are eliminated on the original `n` wires.
-/
noncomputable def synthesizeU2CNOT {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : U2Circuit n :=
  compileMCUCircuit
    (compileTwoLevelListToMCU (factorQubitTwoLevel hn U))

/-- Exact correctness of `U(2) + CNOT` synthesis. -/
theorem synthesizeU2CNOT_correct {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    denoteU2Circuit (synthesizeU2CNOT hn U) = U := by
  rw [synthesizeU2CNOT, compileMCUCircuit_correct,
    compileTwoLevelListToMCU_correct, factorQubitTwoLevel_correct]

/-- Synthesize using only `Rz`, `Ry`, and CNOT, modulo a global phase. -/
noncomputable def synthesizeRotation {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : RotationCircuit n :=
  compileU2CircuitToRotation (synthesizeU2CNOT hn U)

/-- Projective correctness of rotation-only synthesis. -/
theorem synthesizeRotation_correct_upToPhase {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    PhaseEq (denoteRotationCircuit (synthesizeRotation hn U)) U := by
  have h := compileU2CircuitToRotation_correct_upToPhase
    (synthesizeU2CNOT hn U)
  rw [synthesizeU2CNOT_correct hn U] at h
  exact h

/--
Exactly synthesize using `Rz`, `Ry`, CNOT, and an explicit global-phase
primitive.
-/
noncomputable def synthesizeRotationExact {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : RotationPhaseCircuit n :=
  compileU2CircuitToRotationExact (synthesizeU2CNOT hn U)

/-- Exact correctness of rotation synthesis with explicit global phase. -/
theorem synthesizeRotationExact_correct {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    denoteRotationPhaseCircuit (synthesizeRotationExact hn U) = U := by
  rw [synthesizeRotationExact, compileU2CircuitToRotationExact_correct,
    synthesizeU2CNOT_correct]

end QuantumCircuit
