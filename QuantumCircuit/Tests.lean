import QuantumCircuit.Matrix.QubitFactorization
import QuantumCircuit.Circuit.ControlledU
import QuantumCircuit.Circuit.CliffordT
import QuantumCircuit.Circuit.CliffordTDensity
import QuantumCircuit.Circuit.ApproximateUniversality
import QuantumCircuit.Verification
import QuantumCircuit.ApproximationVerification

/-!
# Theorem-level regression tests

These examples exercise closed/base cases without attempting to execute the
classical exact verifiers on arbitrary complex input.
-/

namespace QuantumCircuit.Tests

open QuantumCircuit
open scoped Matrix

/-- In dimension two, an arbitrary unitary is itself a two-level block. -/
def twoLevelFinTwo (U : U2) : TwoLevel 2 where
  i := 0
  j := 1
  hij := by decide
  block := U

/-- The dimension-two two-level embedding is exactly the original block. -/
theorem twoLevelFinTwo_correct (U : U2) :
    (twoLevelFinTwo U).toUnitary = U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [twoLevelFinTwo] using (twoLevelFinTwo U).toUnitary_apply_ii
  · simpa [twoLevelFinTwo] using (twoLevelFinTwo U).toUnitary_apply_ij
  · simpa [twoLevelFinTwo] using (twoLevelFinTwo U).toUnitary_apply_ji
  · simpa [twoLevelFinTwo] using (twoLevelFinTwo U).toUnitary_apply_jj

/-- A singleton chronological factor list gives the expected dimension-two unitary. -/
theorem denote_twoLevelFinTwo_singleton (U : U2) :
    denoteTwoLevelList [twoLevelFinTwo U] = U := by
  simp [denoteTwoLevelList, twoLevelFinTwo_correct]

/-- Regression test for the public dimension-two factorizer. -/
example (U : U2) :
    denoteTwoLevelList (factorTwoLevel (d := 2) (by omega) U) = U :=
  factorTwoLevel_correct (by omega) U

/-- The public dimension-two factorizer emits exactly one two-level block. -/
example (U : U2) :
    (factorTwoLevel (d := 2) (by omega) U).length = 1 := by
  rfl

/-- The general correctness theorem specializes to the identity unitary. -/
example {d : ℕ} (hd : 2 ≤ d) :
    denoteTwoLevelList (factorTwoLevel hd (1 : UMat (Fin d))) = 1 :=
  factorTwoLevel_correct hd 1

/-- The empty two-level factorization is the identity. -/
example : denoteTwoLevelList ([] : List (TwoLevel 2)) = 1 := by simp

/-- Regression test for the fixed Pauli-X matrix convention. -/
example : (pauliX : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), 1; 1, 0] :=
  coe_pauliX

/-- Regression test for the fixed `Rz` convention. -/
example (θ : ℝ) :
    (rz θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp ((-θ / 2 : ℝ) * Complex.I), 0;
         0, Complex.exp ((θ / 2 : ℝ) * Complex.I)] :=
  coe_rz θ

/-- Regression test for the fixed `Ry` convention. -/
example (θ : ℝ) :
    (ry θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
         (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] :=
  coe_ry θ

/-- An embedded Pauli-X primitive has the expected target-block denotation. -/
example {n : ℕ} (target : Fin n) :
    denoteU2Circuit [.single target pauliX] =
      targetBlockUnitary target (fun _ => pauliX) := by
  simp

/-- An embedded `Rz` primitive has the expected target-block denotation. -/
example {n : ℕ} (target : Fin n) (θ : ℝ) :
    denoteRotationCircuit [.rz target θ] =
      targetBlockUnitary target (fun _ => rz θ) := by
  simp

/-- An embedded `Ry` primitive has the expected target-block denotation. -/
example {n : ℕ} (target : Fin n) (θ : ℝ) :
    denoteRotationCircuit [.ry target θ] =
      targetBlockUnitary target (fun _ => ry θ) := by
  simp

/-- CNOT has the specified computational-basis action. -/
example {n : ℕ} (control target : Fin n) (h : control ≠ target) (x : Basis n) :
    Matrix.mulVec
        (denoteCNOT control target h : Matrix (Basis n) (Basis n) ℂ)
        (ket x) =
      ket (cnotBasis control target x) :=
  denoteCNOT_mulVec_ket control target h x

/-- The six-gate singly controlled compiler exactly denotes its MCU specification. -/
example {n : ℕ} (control target : Fin n) (h : control ≠ target) (U : U2) :
    denoteU2Circuit (compileControlledU control target h U) =
      denoteMCU (MCU.controlled control target h true U) :=
  compileControlledU_correct control target h U

/-- A Hamming-adjacent two-level gate compiles to one fully controlled MCU. -/
example {n : ℕ} (gate : QubitTwoLevel n)
    (h : hammingDist gate.x gate.y = 1) :
    (compileQubitTwoLevelToMCU gate).length = 1 :=
  compileQubitTwoLevelToMCU_length_of_hammingDist_eq_one gate h

/-- A negative control is normalized to a positive-only chronological circuit. -/
example :
    let gate : MCU 2 := MCU.controlled 0 1 (by decide) false pauliX
    denotePositiveMCUCircuit (normalizeNegativeControls gate) = denoteMCU gate := by
  exact normalizeNegativeControls_correct _

/-- Compiling a controlled identity gives the identity on the full register. -/
example {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    denoteU2Circuit (compileControlledU control target h (1 : U2)) = 1 := by
  rw [compileControlledU_correct_targetBlock]
  apply Matrix.UnitaryGroup.ext
  intro x y
  rw [targetBlockUnitary_apply]
  simp only [controlledUFamily, ite_self]
  by_cases hxy : x = y
  · subst y
    simp
  · by_cases hrest : (basisTargetEquiv target x).2 =
        (basisTargetEquiv target y).2
    · have hbit : boolFinEquiv (x target) ≠ boolFinEquiv (y target) := by
        intro htarget
        apply hxy
        apply (basisTargetEquiv target).injective
        exact Prod.ext htarget hrest
      simp [hxy, hrest, hbit]
    · simp [hxy, hrest]

/-- Compiling controlled Pauli-X gives exactly CNOT. -/
example {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    denoteU2Circuit (compileControlledU control target h pauliX) =
      denoteCNOT control target h := by
  rw [compileControlledU_correct_targetBlock]
  rfl

/-- A compiled positive multi-controlled X has the specified basis-state action. -/
example {n : ℕ} (gate : PositiveMCU n) (h : gate.block = pauliX)
    (x : Basis n) :
    Matrix.mulVec
        (denoteU2Circuit (compilePositiveMCU gate) :
          Matrix (Basis n) (Basis n) ℂ)
        (ket x) =
      ket (if gate.toMCU.controlsSatisfied
          (basisTargetEquiv gate.target x).2
        then toggleBasis gate.target x else x) :=
  compilePositivePauliX_mulVec_ket gate h x

/-- The exact Boolean verifier exposes precisely its logical specification. -/
example {n : ℕ} (U : UMat (Basis n)) (circuit : U2Circuit n) :
    verifyU2Exact U circuit = true ↔ denoteU2Circuit circuit = U := by
  simp [ExactEquivalentU2]

/-- The projective Boolean verifier exposes precisely phase equivalence. -/
example {n : ℕ} (U : UMat (Basis n)) (circuit : RotationCircuit n) :
    verifyRotationUpToPhase U circuit = true ↔
      PhaseEq (denoteRotationCircuit circuit) U := by
  simp [ProjectivelyEquivalentRotation]

/-- The exact verifier accepts every synthesized exact `U(2) + CNOT` circuit. -/
example {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n)) :
    verifyU2Exact U (synthesizeU2CNOT hn U) = true :=
  verify_synthesizeU2CNOT hn U

/-- The exact verifier accepts synthesized rotations with explicit global phase. -/
example {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n)) :
    verifyRotationExact U (synthesizeRotationExact hn U) = true :=
  verify_synthesizeRotationExact hn U

/-- The projective verifier accepts synthesized rotation-only circuits. -/
example {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n)) :
    verifyRotationUpToPhase U (synthesizeRotation hn U) = true :=
  verify_synthesizeRotation_upToPhase hn U

/-- Hadamard is an involution in the public Clifford+T gate API. -/
example : hadamard ^ 2 = (1 : U2) :=
  hadamard_sq

/-- Eight applications of `T` are exactly the identity. -/
example : tGate ^ 8 = (1 : U2) :=
  tGate_pow_eight

/-- The public one-qubit density theorem produces an approximating `H`/`T` word. -/
example (U : U2) {ε : ℝ} (hε : 0 < ε) :
    ∃ word : HTWord,
      ApproxPhaseEq ε (denoteHTWord word) U :=
  exists_htWord_approx U hε

/-- Top-level Clifford+T synthesis meets every positive requested tolerance. -/
example {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n))
    (ε : ℝ) (hε : 0 < ε) :
    ApproxPhaseEq ε
      (denoteCliffordTCircuit (synthesizeCliffordT hn U ε hε))
      U :=
  synthesizeCliffordT_correct_upToPhase hn U ε hε

/-- The logical verifier accepts every synthesized Clifford+T approximation. -/
example {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n))
    (ε : ℝ) (hε : 0 < ε) :
    verifyCliffordTApproximation U ε
      (synthesizeCliffordT hn U ε hε) = true :=
  verify_synthesizeCliffordT hn U ε hε

end QuantumCircuit.Tests
