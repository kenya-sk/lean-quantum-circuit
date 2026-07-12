import QuantumCircuit.Circuit.EulerZYZ
import QuantumCircuit.Circuit.Semantics

/-!
# Compilation of arbitrary one-qubit gates to rotations

For Euler data `(z, α, β, γ)`, the chronological list
`[Rz γ, Ry β, Rz α]` denotes `Rz α * Ry β * Rz γ`.  The projective compiler
drops `z`; the exact compiler emits a global-phase gate.
-/

namespace QuantumCircuit

/-- Target-block embeddings preserve pointwise multiplication of block families. -/
theorem targetBlockUnitary_mul {n : ℕ} (target : Fin n)
    (left right : TargetRest n target → U2) :
    targetBlockUnitary target (fun rest => left rest * right rest) =
      targetBlockUnitary target left * targetBlockUnitary target right := by
  unfold targetBlockUnitary
  rw [← UMat.reindex_mul]
  apply congrArg (UMat.reindex (basisTargetEquiv target).symm)
  apply Matrix.UnitaryGroup.ext
  intro i j
  exact congrFun (congrFun
    (Matrix.blockDiagonal_mul
      (fun rest => (left rest : Matrix (Fin 2) (Fin 2) ℂ))
      (fun rest => (right rest : Matrix (Fin 2) (Fin 2) ℂ))) i) j

/-- A scalar equality of two-dimensional blocks lifts to the same global scalar
equality after embedding on any target wire. -/
theorem targetBlockUnitary_smul {n : ℕ} (target : Fin n) (phase : Circle)
    (U V : U2)
    (hUV : (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (phase : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    (targetBlockUnitary target (fun _ => U) : Matrix (Basis n) (Basis n) ℂ) =
      (phase : ℂ) •
        (targetBlockUnitary target (fun _ => V) : Matrix (Basis n) (Basis n) ℂ) := by
  ext x y
  rw [targetBlockUnitary_apply]
  change _ = (phase : ℂ) * targetBlockUnitary target (fun _ => V) x y
  rw [targetBlockUnitary_apply]
  by_cases hrest :
      (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2
  · simp only [hrest, ↓reduceIte]
    exact congrFun (congrFun hUV (basisTargetEquiv target x).1)
      (basisTargetEquiv target y).1
  · simp [hrest]

/-- The three chronological rotation gates associated to Euler angles. -/
def eulerRotationCircuit {n : ℕ} (target : Fin n)
    (data : Circle × ℝ × ℝ × ℝ) : RotationCircuit n :=
  [.rz target data.2.2.2, .ry target data.2.2.1, .rz target data.2.1]

/-- Denotation of `eulerRotationCircuit` is the stated `Rz-Ry-Rz` product. -/
theorem denote_eulerRotationCircuit {n : ℕ} (target : Fin n)
    (data : Circle × ℝ × ℝ × ℝ) :
    denoteRotationCircuit (eulerRotationCircuit target data) =
      targetBlockUnitary target (fun _ =>
        rz data.2.1 * ry data.2.2.1 * rz data.2.2.2) := by
  simp only [eulerRotationCircuit, denoteRotationCircuit_cons,
    denoteRotationCircuit_nil, denoteRotationGate_rz, one_mul]
  rw [denoteRotationGate_ry]
  rw [← targetBlockUnitary_mul]
  rw [← targetBlockUnitary_mul]

/-- Compile one exact-language primitive to `Rz`, `Ry`, and CNOT, dropping
the Euler global phase. -/
noncomputable def compileU2GateToRotation {n : ℕ} :
    U2Gate n → RotationCircuit n
  | .single target U => eulerRotationCircuit target (eulerZYZ U)
  | .cnot control target h => [.cnot control target h]

/-- Correctness of the projective primitive-gate compiler. -/
theorem compileU2GateToRotation_correct_upToPhase {n : ℕ} (gate : U2Gate n) :
    PhaseEq (denoteRotationCircuit (compileU2GateToRotation gate))
      (denoteU2Gate gate) := by
  cases gate with
  | single target U =>
      apply PhaseEq.symm
      refine ⟨(eulerZYZ U).1, ?_⟩
      rw [compileU2GateToRotation, denote_eulerRotationCircuit,
        denoteU2Gate_single]
      exact targetBlockUnitary_smul target (eulerZYZ U).1 U
        (rz (eulerZYZ U).2.1 * ry (eulerZYZ U).2.2.1 *
          rz (eulerZYZ U).2.2.2) (eulerZYZ_correct U)
  | cnot control target h =>
      simp [compileU2GateToRotation]
      exact PhaseEq.refl _

/-- Compile one exact-language primitive to rotations with an explicit global phase. -/
noncomputable def compileU2GateToRotationExact {n : ℕ} :
    U2Gate n → RotationPhaseCircuit n
  | .single target U =>
      let data := eulerZYZ U
      [.globalPhase data.1, .rz target data.2.2.2,
        .ry target data.2.2.1, .rz target data.2.1]
  | .cnot control target h => [.cnot control target h]

/-- Correctness of the exact primitive-gate compiler. -/
theorem compileU2GateToRotationExact_correct {n : ℕ} (gate : U2Gate n) :
    denoteRotationPhaseCircuit (compileU2GateToRotationExact gate) =
      denoteU2Gate gate := by
  cases gate with
  | single target U =>
      simp only [compileU2GateToRotationExact, denoteRotationPhaseCircuit_cons,
        denoteRotationPhaseCircuit_nil, denoteRotationPhaseGate_globalPhase,
        denoteRotationPhaseGate_rz, denoteRotationPhaseGate_ry, one_mul,
        denoteU2Gate_single]
      rw [← targetBlockUnitary_mul, ← targetBlockUnitary_mul]
      apply Subtype.ext
      exact (mul_globalPhase_coe
        (targetBlockUnitary target (fun _ =>
          rz (eulerZYZ U).2.1 * ry (eulerZYZ U).2.2.1 *
            rz (eulerZYZ U).2.2.2)) (eulerZYZ U).1).trans
        (targetBlockUnitary_smul target (eulerZYZ U).1 U
          (rz (eulerZYZ U).2.1 * ry (eulerZYZ U).2.2.1 *
            rz (eulerZYZ U).2.2.2) (eulerZYZ_correct U)).symm
  | cnot control target h =>
      simp [compileU2GateToRotationExact]

/-- Compile an exact circuit gate-by-gate to the rotation-only language. -/
noncomputable def compileU2CircuitToRotation {n : ℕ}
    (circuit : U2Circuit n) : RotationCircuit n :=
  circuit.flatMap compileU2GateToRotation

/-- Projective correctness of whole-circuit rotation compilation. -/
theorem compileU2CircuitToRotation_correct_upToPhase {n : ℕ}
    (circuit : U2Circuit n) :
    PhaseEq (denoteRotationCircuit (compileU2CircuitToRotation circuit))
      (denoteU2Circuit circuit) := by
  induction circuit with
  | nil => exact PhaseEq.refl _
  | cons gate circuit ih =>
      rw [compileU2CircuitToRotation, List.flatMap_cons,
        denoteRotationCircuit_append, denoteU2Circuit_cons]
      exact PhaseEq.mul ih (compileU2GateToRotation_correct_upToPhase gate)

/-- Compile an exact circuit gate-by-gate to rotations plus global phases. -/
noncomputable def compileU2CircuitToRotationExact {n : ℕ}
    (circuit : U2Circuit n) : RotationPhaseCircuit n :=
  circuit.flatMap compileU2GateToRotationExact

/-- Exact correctness of whole-circuit rotation compilation. -/
theorem compileU2CircuitToRotationExact_correct {n : ℕ}
    (circuit : U2Circuit n) :
    denoteRotationPhaseCircuit (compileU2CircuitToRotationExact circuit) =
      denoteU2Circuit circuit := by
  induction circuit with
  | nil => rfl
  | cons gate circuit ih =>
      change denoteRotationPhaseCircuit
          (compileU2GateToRotationExact gate ++
            compileU2CircuitToRotationExact circuit) =
        denoteU2Circuit circuit * denoteU2Gate gate
      rw [denoteRotationPhaseCircuit_append, ih,
        compileU2GateToRotationExact_correct]

end QuantumCircuit
