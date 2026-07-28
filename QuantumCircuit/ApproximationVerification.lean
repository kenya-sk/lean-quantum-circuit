import QuantumCircuit.Circuit.ApproximateUniversality

/-!
# Verification and certificates for Clifford+T approximation

Approximation of matrices with arbitrary complex entries is not generally
decidable by an executable procedure.  The Boolean verifier below therefore
uses classical decidability.  The certificate type carries the proposition
checked by the Lean kernel.
-/

namespace QuantumCircuit

/-- Projective operator-norm correctness specification for a Clifford+T
circuit. -/
def ProjectivelyApproximateCliffordT {n : ℕ} (U : UMat (Basis n))
    (ε : ℝ) (circuit : CliffordTCircuit n) : Prop :=
  ApproxPhaseEq ε (denoteCliffordTCircuit circuit) U

/-- Classical verifier for projective Clifford+T approximation.

This is a logical interface, not a floating-point checker.
-/
noncomputable def verifyCliffordTApproximation {n : ℕ}
    (U : UMat (Basis n)) (ε : ℝ) (circuit : CliffordTCircuit n) : Bool := by
  classical
  exact if ProjectivelyApproximateCliffordT U ε circuit then true else false

/-- Complete logical specification of `verifyCliffordTApproximation`. -/
@[simp]
theorem verifyCliffordTApproximation_eq_true_iff {n : ℕ}
    (U : UMat (Basis n)) (ε : ℝ) (circuit : CliffordTCircuit n) :
    verifyCliffordTApproximation U ε circuit = true ↔
      ProjectivelyApproximateCliffordT U ε circuit := by
  classical
  simp [verifyCliffordTApproximation]

/-- The false result is exactly failure of the approximation specification. -/
@[simp]
theorem verifyCliffordTApproximation_eq_false_iff {n : ℕ}
    (U : UMat (Basis n)) (ε : ℝ) (circuit : CliffordTCircuit n) :
    verifyCliffordTApproximation U ε circuit = false ↔
      ¬ProjectivelyApproximateCliffordT U ε circuit := by
  classical
  simp [verifyCliffordTApproximation]

/-- A finite Clifford+T circuit bundled with a kernel-checked approximation
proof. -/
structure CliffordTApproximationCertificate {n : ℕ}
    (U : UMat (Basis n)) (ε : ℝ) where
  /-- The proposed `H`/`T`/CNOT circuit. -/
  circuit : CliffordTCircuit n
  /-- Kernel-checked projective operator-norm bound. -/
  correct : ApproxPhaseEq ε (denoteCliffordTCircuit circuit) U

/-- Package the top-level synthesized circuit and its correctness proof. -/
noncomputable def synthesizeCliffordTApproximationCertificate {n : ℕ}
    (hn : 1 ≤ n) (U : UMat (Basis n)) (ε : ℝ) (hε : 0 < ε) :
    CliffordTApproximationCertificate U ε where
  circuit := synthesizeCliffordT hn U ε hε
  correct := synthesizeCliffordT_correct_upToPhase hn U ε hε

/-- Every approximation certificate is accepted by the classical verifier. -/
@[simp]
theorem CliffordTApproximationCertificate.verify_eq_true
    {n : ℕ} {U : UMat (Basis n)} {ε : ℝ}
    (certificate : CliffordTApproximationCertificate U ε) :
    verifyCliffordTApproximation U ε certificate.circuit = true := by
  rw [verifyCliffordTApproximation_eq_true_iff]
  exact certificate.correct

/-- The verifier accepts every top-level synthesized Clifford+T circuit. -/
@[simp]
theorem verify_synthesizeCliffordT {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) (ε : ℝ) (hε : 0 < ε) :
    verifyCliffordTApproximation U ε
      (synthesizeCliffordT hn U ε hε) = true := by
  rw [verifyCliffordTApproximation_eq_true_iff]
  exact synthesizeCliffordT_correct_upToPhase hn U ε hε

end QuantumCircuit
