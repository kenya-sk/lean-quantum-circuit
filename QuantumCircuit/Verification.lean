import QuantumCircuit.Circuit.Universality

/-!
# Verification predicates and kernel-checkable certificates

Exact equality of arbitrary real/complex matrices is not computationally
decidable.  The Boolean functions in this module therefore use classical
decidability and are deliberately `noncomputable`; their value is specified by
kernel-checked `= true ↔ ...` theorems.
-/

namespace QuantumCircuit

/-! ## Specifications -/

/-- Exact correctness specification for a `U(2) + CNOT` circuit. -/
def ExactEquivalentU2 {n : ℕ} (U : UMat (Basis n)) (circuit : U2Circuit n) : Prop :=
  denoteU2Circuit circuit = U

/-- Exact correctness specification for a rotation circuit with global phases. -/
def ExactEquivalentRotationPhase {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationPhaseCircuit n) : Prop :=
  denoteRotationPhaseCircuit circuit = U

/-- Projective correctness specification for a rotation-only circuit. -/
def ProjectivelyEquivalentRotation {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationCircuit n) : Prop :=
  PhaseEq (denoteRotationCircuit circuit) U

/-! ## Classical Boolean verifiers -/

/-- Classical, non-executable-in-general exact verifier for `U(2) + CNOT`. -/
noncomputable def verifyU2Exact {n : ℕ} (U : UMat (Basis n))
    (circuit : U2Circuit n) : Bool :=
  by
    classical
    exact if denoteU2Circuit circuit = U then true else false

/-- Complete logical specification of `verifyU2Exact`. -/
@[simp]
theorem verifyU2Exact_eq_true_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : U2Circuit n) :
    verifyU2Exact U circuit = true ↔ ExactEquivalentU2 U circuit := by
  classical
  simp [verifyU2Exact, ExactEquivalentU2]

/-- The false result of `verifyU2Exact` is exactly failure of its specification. -/
@[simp]
theorem verifyU2Exact_eq_false_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : U2Circuit n) :
    verifyU2Exact U circuit = false ↔ ¬ ExactEquivalentU2 U circuit := by
  classical
  simp [verifyU2Exact, ExactEquivalentU2]

/-- Classical, non-executable-in-general exact verifier for rotations plus global phase. -/
noncomputable def verifyRotationExact {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationPhaseCircuit n) : Bool :=
  by
    classical
    exact if denoteRotationPhaseCircuit circuit = U then true else false

/-- Complete logical specification of `verifyRotationExact`. -/
@[simp]
theorem verifyRotationExact_eq_true_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationPhaseCircuit n) :
    verifyRotationExact U circuit = true ↔
      ExactEquivalentRotationPhase U circuit := by
  classical
  simp [verifyRotationExact, ExactEquivalentRotationPhase]

/-- The false result of `verifyRotationExact` is exactly failure of its specification. -/
@[simp]
theorem verifyRotationExact_eq_false_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationPhaseCircuit n) :
    verifyRotationExact U circuit = false ↔
      ¬ ExactEquivalentRotationPhase U circuit := by
  classical
  simp [verifyRotationExact, ExactEquivalentRotationPhase]

/-- Classical projective verifier for a rotation-only circuit. -/
noncomputable def verifyRotationUpToPhase {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationCircuit n) : Bool :=
  by
    classical
    exact if PhaseEq (denoteRotationCircuit circuit) U then true else false

/-- Complete logical specification of `verifyRotationUpToPhase`. -/
@[simp]
theorem verifyRotationUpToPhase_eq_true_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationCircuit n) :
    verifyRotationUpToPhase U circuit = true ↔
      ProjectivelyEquivalentRotation U circuit := by
  classical
  simp [verifyRotationUpToPhase, ProjectivelyEquivalentRotation]

/-- The false result of the projective verifier is exactly failure of phase equivalence. -/
@[simp]
theorem verifyRotationUpToPhase_eq_false_iff {n : ℕ} (U : UMat (Basis n))
    (circuit : RotationCircuit n) :
    verifyRotationUpToPhase U circuit = false ↔
      ¬ ProjectivelyEquivalentRotation U circuit := by
  classical
  simp [verifyRotationUpToPhase, ProjectivelyEquivalentRotation]

/-- Verify projective equality against a supplied phase witness.

Supplying the witness avoids existential phase search, but equality over
arbitrary complex entries remains classically noncomputable.
-/
noncomputable def verifyRotationWithPhaseWitness {n : ℕ}
    (U : UMat (Basis n)) (circuit : RotationCircuit n) (phase : Circle) : Bool :=
  by
    classical
    exact if (denoteRotationCircuit circuit : Matrix (Basis n) (Basis n) ℂ) =
        (phase : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ)
      then true else false

/-- Complete specification of the verifier with an explicit phase witness. -/
@[simp]
theorem verifyRotationWithPhaseWitness_eq_true_iff {n : ℕ}
    (U : UMat (Basis n)) (circuit : RotationCircuit n) (phase : Circle) :
    verifyRotationWithPhaseWitness U circuit phase = true ↔
      (denoteRotationCircuit circuit : Matrix (Basis n) (Basis n) ℂ) =
        (phase : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ) := by
  classical
  simp [verifyRotationWithPhaseWitness]

/-! ## Kernel-checkable certificates -/

/-- A `U(2) + CNOT` circuit bundled with a proof of exact correctness. -/
structure U2DecompositionCertificate {n : ℕ} (U : UMat (Basis n)) where
  /-- The proposed primitive circuit. -/
  circuit : U2Circuit n
  /-- Kernel-checked exact denotation equality. -/
  correct : denoteU2Circuit circuit = U

/-- A rotation-only circuit bundled with an explicit global phase witness. -/
structure RotationDecompositionCertificate {n : ℕ} (U : UMat (Basis n)) where
  /-- The proposed rotation-only circuit. -/
  circuit : RotationCircuit n
  /-- The global phase relating the circuit to `U`. -/
  phase : Circle
  /-- Kernel-checked matrix equality using `phase`. -/
  correct :
    (denoteRotationCircuit circuit : Matrix (Basis n) (Basis n) ℂ) =
      (phase : ℂ) • (U : Matrix (Basis n) (Basis n) ℂ)

/-- A rotation-and-phase circuit bundled with a proof of exact correctness. -/
structure RotationExactDecompositionCertificate {n : ℕ} (U : UMat (Basis n)) where
  /-- The proposed exact rotation-and-phase circuit. -/
  circuit : RotationPhaseCircuit n
  /-- Kernel-checked exact denotation equality. -/
  correct : denoteRotationPhaseCircuit circuit = U

/-- Package an already-proved exact circuit as a certificate for its denotation. -/
def U2DecompositionCertificate.ofCircuit {n : ℕ} (circuit : U2Circuit n) :
    U2DecompositionCertificate (denoteU2Circuit circuit) where
  circuit := circuit
  correct := rfl

/-- Compile an exact circuit to rotations and retain the phase witness selected
by the projective correctness theorem. -/
noncomputable def compileU2CircuitToRotationCertificate {n : ℕ}
    (circuit : U2Circuit n) :
    RotationDecompositionCertificate (denoteU2Circuit circuit) := by
  let h := compileU2CircuitToRotation_correct_upToPhase circuit
  exact
    { circuit := compileU2CircuitToRotation circuit
      phase := Classical.choose h
      correct := Classical.choose_spec h }

/-- Compile an exact circuit to rotations plus explicit global phases and
package the exact equality as a certificate. -/
noncomputable def compileU2CircuitToRotationExactCertificate {n : ℕ}
    (circuit : U2Circuit n) :
    RotationExactDecompositionCertificate (denoteU2Circuit circuit) where
  circuit := compileU2CircuitToRotationExact circuit
  correct := compileU2CircuitToRotationExact_correct circuit

/-- Synthesize and package an exact `U(2) + CNOT` decomposition certificate. -/
noncomputable def synthesizeU2CNOTCertificate {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : U2DecompositionCertificate U where
  circuit := synthesizeU2CNOT hn U
  correct := synthesizeU2CNOT_correct hn U

/-- Synthesize and package a rotation-only certificate with an explicit phase witness. -/
noncomputable def synthesizeRotationCertificate {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : RotationDecompositionCertificate U := by
  let h := synthesizeRotation_correct_upToPhase hn U
  exact
    { circuit := synthesizeRotation hn U
      phase := Classical.choose h
      correct := Classical.choose_spec h }

/-- Synthesize and package an exact rotation-plus-phase certificate. -/
noncomputable def synthesizeRotationExactCertificate {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : RotationExactDecompositionCertificate U where
  circuit := synthesizeRotationExact hn U
  correct := synthesizeRotationExact_correct hn U

/-- Every exact `U(2) + CNOT` certificate is accepted by the classical verifier. -/
@[simp]
theorem U2DecompositionCertificate.verify_eq_true {n : ℕ} {U : UMat (Basis n)}
    (certificate : U2DecompositionCertificate U) :
    verifyU2Exact U certificate.circuit = true := by
  rw [verifyU2Exact_eq_true_iff]
  exact certificate.correct

/-- Every exact rotation certificate is accepted by the classical verifier. -/
@[simp]
theorem RotationExactDecompositionCertificate.verify_eq_true
    {n : ℕ} {U : UMat (Basis n)}
    (certificate : RotationExactDecompositionCertificate U) :
    verifyRotationExact U certificate.circuit = true := by
  rw [verifyRotationExact_eq_true_iff]
  exact certificate.correct

/-- The phase from a projective certificate is accepted by the witness verifier. -/
@[simp]
theorem RotationDecompositionCertificate.verifyWitness_eq_true
    {n : ℕ} {U : UMat (Basis n)}
    (certificate : RotationDecompositionCertificate U) :
    verifyRotationWithPhaseWitness U certificate.circuit certificate.phase = true := by
  rw [verifyRotationWithPhaseWitness_eq_true_iff]
  exact certificate.correct

/-! ## Verification of synthesized circuits -/

/-- The exact verifier accepts every synthesized `U(2) + CNOT` circuit. -/
@[simp]
theorem verify_synthesizeU2CNOT {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    verifyU2Exact U (synthesizeU2CNOT hn U) = true := by
  rw [verifyU2Exact_eq_true_iff]
  exact synthesizeU2CNOT_correct hn U

/-- The exact verifier accepts every synthesized rotation-plus-phase circuit. -/
@[simp]
theorem verify_synthesizeRotationExact {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    verifyRotationExact U (synthesizeRotationExact hn U) = true := by
  rw [verifyRotationExact_eq_true_iff]
  exact synthesizeRotationExact_correct hn U

/-- The projective verifier accepts every synthesized rotation-only circuit. -/
@[simp]
theorem verify_synthesizeRotation_upToPhase {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    verifyRotationUpToPhase U (synthesizeRotation hn U) = true := by
  rw [verifyRotationUpToPhase_eq_true_iff]
  exact synthesizeRotation_correct_upToPhase hn U

end QuantumCircuit
