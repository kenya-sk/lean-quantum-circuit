import QuantumCircuit.Circuit.Basis
import QuantumCircuit.Circuit.Syntax
import QuantumCircuit.Circuit.Rotations
import QuantumCircuit.PhaseEq

/-!
# Matrix semantics of quantum circuits

Gate lists are chronological: the first gate in the list acts first and hence
occurs on the right of the denoting matrix product.
-/

namespace QuantumCircuit

/-! ## Target-block unitaries -/

/-- A block-diagonal family of two-dimensional unitaries is unitary. -/
def blockDiagonalUnitary {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (family : ρ → U2) : UMat (Fin 2 × ρ) :=
  ⟨Matrix.blockDiagonal (fun rest => (family rest : Matrix (Fin 2) (Fin 2) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    have hblocks :
        (fun rest =>
            (family rest : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              (family rest : Matrix (Fin 2) (Fin 2) ℂ)) =
          (1 : ρ → Matrix (Fin 2) (Fin 2) ℂ) := by
      funext rest
      change star (family rest : Matrix (Fin 2) (Fin 2) ℂ) *
        (family rest : Matrix (Fin 2) (Fin 2) ℂ) = 1
      exact Matrix.UnitaryGroup.star_mul_self (family rest)
    rw [hblocks, Matrix.blockDiagonal_one]⟩

/-- Entrywise semantics of a block-diagonal unitary family. -/
@[simp]
theorem blockDiagonalUnitary_apply {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (family : ρ → U2) (i j : Fin 2) (r s : ρ) :
    blockDiagonalUnitary family (i, r) (j, s) =
      if r = s then family r i j else 0 :=
  rfl

/-- Apply a rest-dependent two-dimensional unitary to one target wire.

`basisTargetEquiv` moves the target bit to the first component.  The remaining
wires select a diagonal block, and `UMat.reindex` returns the result to the
original computational basis.
-/
def targetBlockUnitary {n : ℕ} (target : Fin n)
    (family : TargetRest n target → U2) : UMat (Basis n) :=
  UMat.reindex (basisTargetEquiv target).symm (blockDiagonalUnitary family)

/-- Entrywise semantics of a target-block unitary. -/
@[simp]
theorem targetBlockUnitary_apply {n : ℕ} (target : Fin n)
    (family : TargetRest n target → U2) (x y : Basis n) :
    targetBlockUnitary target family x y =
      if (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2 then
        family (basisTargetEquiv target x).2
          (basisTargetEquiv target x).1 (basisTargetEquiv target y).1
      else 0 :=
  rfl

/-- Action of a target-block unitary on a computational-basis ket. -/
theorem targetBlockUnitary_mulVec_ket {n : ℕ} (target : Fin n)
    (family : TargetRest n target → U2) (x y : Basis n) :
    Matrix.mulVec
        (targetBlockUnitary target family : Matrix (Basis n) (Basis n) ℂ)
        (ket y) x =
      if (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2 then
        family (basisTargetEquiv target x).2
          (basisTargetEquiv target x).1 (basisTargetEquiv target y).1
      else 0 := by
  rw [ket, Matrix.mulVec_single_one]
  exact targetBlockUnitary_apply target family x y

/-! ## CNOT -/

/-- The computational-basis state obtained by applying CNOT. -/
def cnotBasis {n : ℕ} (control target : Fin n) (x : Basis n) : Basis n :=
  (basisTargetEquiv target).symm
    (boolFinEquiv (if x control then !(x target) else x target),
      (basisTargetEquiv target x).2)

/-- Splitting a CNOT-updated basis state exposes the toggled target and unchanged rest. -/
@[simp]
theorem basisTargetEquiv_cnotBasis {n : ℕ} (control target : Fin n) (x : Basis n) :
    basisTargetEquiv target (cnotBasis control target x) =
      (boolFinEquiv (if x control then !(x target) else x target),
        (basisTargetEquiv target x).2) :=
  (basisTargetEquiv target).apply_symm_apply _

/-- CNOT toggles its target exactly when the control bit is `true`. -/
@[simp]
theorem cnotBasis_target {n : ℕ} (control target : Fin n) (x : Basis n) :
    cnotBasis control target x target =
      if x control then !(x target) else x target := by
  apply boolFinEquiv.injective
  change (basisTargetEquiv target (cnotBasis control target x)).1 =
    (boolFinEquiv (if x control then !(x target) else x target),
      (basisTargetEquiv target x).2).1
  exact congrArg Prod.fst (basisTargetEquiv_cnotBasis control target x)

/-- CNOT leaves every non-target wire unchanged. -/
theorem cnotBasis_apply_of_ne {n : ℕ} (control target wire : Fin n)
    (hwire : wire ≠ target) (x : Basis n) :
    cnotBasis control target x wire = x wire := by
  have hrest := congrArg Prod.snd (basisTargetEquiv_cnotBasis control target x)
  exact congrFun hrest ⟨wire, hwire⟩

/-- CNOT leaves its distinct control wire unchanged. -/
@[simp]
theorem cnotBasis_control {n : ℕ} (control target : Fin n)
    (h : control ≠ target) (x : Basis n) :
    cnotBasis control target x control = x control :=
  cnotBasis_apply_of_ne control target control h x

/-- Pauli `X` maps a Boolean input bit to its negation. -/
@[simp]
theorem pauliX_bool_apply (output input : Bool) :
    pauliX (boolFinEquiv output) (boolFinEquiv input) =
      if output = !input then 1 else 0 := by
  cases output <;> cases input <;> simp

/-- The unitary denotation of a CNOT gate. -/
def denoteCNOT {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    UMat (Basis n) :=
  targetBlockUnitary target fun rest =>
    if rest ⟨control, h⟩ then pauliX else 1

/-- Entrywise semantics of CNOT in the target/rest decomposition. -/
@[simp]
theorem denoteCNOT_apply {n : ℕ} (control target : Fin n) (h : control ≠ target)
    (x y : Basis n) :
    denoteCNOT control target h x y =
      if (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2 then
        (if x control then pauliX else 1)
          (boolFinEquiv (x target)) (boolFinEquiv (y target))
      else 0 := by
  rw [denoteCNOT, targetBlockUnitary_apply]
  simp
  rfl

/-- CNOT sends each computational-basis ket to the classically updated ket. -/
theorem denoteCNOT_mulVec_ket {n : ℕ} (control target : Fin n)
    (h : control ≠ target) (x : Basis n) :
    Matrix.mulVec (denoteCNOT control target h : Matrix (Basis n) (Basis n) ℂ) (ket x) =
      ket (cnotBasis control target x) := by
  funext y
  unfold denoteCNOT
  rw [targetBlockUnitary_mulVec_ket]
  simp only [basisTargetEquiv_fst, basisTargetEquiv_snd_apply]
  have heq :
      y = cnotBasis control target x ↔
        (basisTargetEquiv target y).2 = (basisTargetEquiv target x).2 ∧
          y target = (if x control then !(x target) else x target) := by
    constructor
    · intro hxy
      subst y
      simp
    · rintro ⟨hrest, htarget⟩
      apply (basisTargetEquiv target).injective
      apply Prod.ext
      · simp [htarget]
      · simpa using hrest
  simp only [ket, Pi.single_apply]
  by_cases hrest :
      (basisTargetEquiv target y).2 = (basisTargetEquiv target x).2
  · have hcontrol := congrFun hrest ⟨control, h⟩
    change y control = x control at hcontrol
    rw [if_pos hrest]
    cases hxcontrol : x control <;> cases hxtarget : x target <;>
      cases hytarget : y target <;>
      simp [hxcontrol, hcontrol, hxtarget, hytarget, heq, hrest]
  · rw [if_neg hrest]
    simp [heq, hrest]

/-! ## Multi-controlled gates -/

/-- Read a wire from a non-target assignment, using `false` only at the omitted target. -/
def targetRestValue {n : ℕ} (target : Fin n) (rest : TargetRest n target)
    (wire : Fin n) : Bool :=
  if h : wire = target then false else rest ⟨wire, h⟩

/-- Reading a non-target wire from `TargetRest` returns its stored value. -/
@[simp]
theorem targetRestValue_of_ne {n : ℕ} (target wire : Fin n)
    (rest : TargetRest n target) (h : wire ≠ target) :
    targetRestValue target rest wire = rest ⟨wire, h⟩ := by
  simp [targetRestValue, h]

namespace MCU

/-- Whether every positive or negative control literal is enabled by a rest assignment. -/
def controlsSatisfied {n : ℕ} (gate : MCU n) (rest : TargetRest n gate.target) : Bool :=
  gate.controls.all fun literal =>
    targetRestValue gate.target rest literal.wire == literal.expected

/-- Propositional characterization of `MCU.controlsSatisfied`. -/
theorem controlsSatisfied_eq_true_iff {n : ℕ} (gate : MCU n)
    (rest : TargetRest n gate.target) :
    gate.controlsSatisfied rest = true ↔
      ∀ literal ∈ gate.controls,
        targetRestValue gate.target rest literal.wire = literal.expected := by
  simp [controlsSatisfied]

/-- On a split basis state, control satisfaction reads the original wire bits. -/
theorem controlsSatisfied_basis_iff {n : ℕ} (gate : MCU n) (x : Basis n) :
    gate.controlsSatisfied (basisTargetEquiv gate.target x).2 = true ↔
      ∀ literal ∈ gate.controls, x literal.wire = literal.expected := by
  rw [controlsSatisfied_eq_true_iff]
  constructor
  · intro hs literal hmem
    have hne : literal.wire ≠ gate.target := by
      intro heq
      apply gate.target_not_control
      exact heq ▸ List.mem_map_of_mem hmem
    simpa [targetRestValue, hne] using hs literal hmem
  · intro hs literal hmem
    have hne : literal.wire ≠ gate.target := by
      intro heq
      apply gate.target_not_control
      exact heq ▸ List.mem_map_of_mem hmem
    simpa [targetRestValue, hne] using hs literal hmem

end MCU

/-- Denotation of a positive- or negative-controlled one-qubit unitary. -/
def denoteMCU {n : ℕ} (gate : MCU n) : UMat (Basis n) :=
  targetBlockUnitary gate.target fun rest =>
    if gate.controlsSatisfied rest then gate.block else 1

/-- Entrywise semantics of an MCU. -/
@[simp]
theorem denoteMCU_apply {n : ℕ} (gate : MCU n) (x y : Basis n) :
    denoteMCU gate x y =
      if (basisTargetEquiv gate.target x).2 = (basisTargetEquiv gate.target y).2 then
        (if gate.controlsSatisfied (basisTargetEquiv gate.target x).2 then gate.block else 1)
          (boolFinEquiv (x gate.target)) (boolFinEquiv (y gate.target))
      else 0 := by
  rw [denoteMCU, targetBlockUnitary_apply]
  simp

/-- Action of an MCU on a computational-basis ket. -/
theorem denoteMCU_mulVec_ket {n : ℕ} (gate : MCU n) (x y : Basis n) :
    Matrix.mulVec (denoteMCU gate : Matrix (Basis n) (Basis n) ℂ) (ket y) x =
      if (basisTargetEquiv gate.target x).2 = (basisTargetEquiv gate.target y).2 then
        (if gate.controlsSatisfied (basisTargetEquiv gate.target x).2 then gate.block else 1)
          (boolFinEquiv (x gate.target)) (boolFinEquiv (y gate.target))
      else 0 := by
  rw [denoteMCU, targetBlockUnitary_mulVec_ket]
  simp

/-- Denotation of a positive-only multi-controlled unitary. -/
def denotePositiveMCU {n : ℕ} (gate : PositiveMCU n) : UMat (Basis n) :=
  denoteMCU gate.toMCU

/-- A positive-only MCU has the same denotation as its underlying `MCU`. -/
@[simp]
theorem denotePositiveMCU_eq_denoteMCU {n : ℕ} (gate : PositiveMCU n) :
    denotePositiveMCU gate = denoteMCU gate.toMCU :=
  rfl

/-! ## Primitive-gate denotations -/

/-- Matrix denotation of an exact `U(2) + CNOT` primitive gate. -/
def denoteU2Gate {n : ℕ} : U2Gate n → UMat (Basis n)
  | .single target block => targetBlockUnitary target fun _ => block
  | .cnot control target h => denoteCNOT control target h

/-- Denotation of an arbitrary one-qubit gate at a target wire. -/
@[simp]
theorem denoteU2Gate_single {n : ℕ} (target : Fin n) (block : U2) :
    denoteU2Gate (.single target block) = targetBlockUnitary target (fun _ => block) :=
  rfl

/-- Denotation of the CNOT constructor in the exact gate language. -/
@[simp]
theorem denoteU2Gate_cnot {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    denoteU2Gate (.cnot control target h) = denoteCNOT control target h :=
  rfl

/-- Matrix denotation of a rotation-language primitive gate. -/
noncomputable def denoteRotationGate {n : ℕ} : RotationGate n → UMat (Basis n)
  | .rz target angle => targetBlockUnitary target fun _ => rz angle
  | .ry target angle => targetBlockUnitary target fun _ => ry angle
  | .cnot control target h => denoteCNOT control target h

/-- Denotation of an `Rz` primitive. -/
@[simp]
theorem denoteRotationGate_rz {n : ℕ} (target : Fin n) (angle : ℝ) :
    denoteRotationGate (.rz target angle) = targetBlockUnitary target (fun _ => rz angle) :=
  rfl

/-- Denotation of an `Ry` primitive. -/
@[simp]
theorem denoteRotationGate_ry {n : ℕ} (target : Fin n) (angle : ℝ) :
    denoteRotationGate (.ry target angle) = targetBlockUnitary target (fun _ => ry angle) :=
  rfl

/-- Denotation of a CNOT primitive in the rotation language. -/
@[simp]
theorem denoteRotationGate_cnot {n : ℕ}
    (control target : Fin n) (h : control ≠ target) :
    denoteRotationGate (.cnot control target h) = denoteCNOT control target h :=
  rfl

/-- Matrix denotation of a rotation-and-global-phase primitive gate. -/
noncomputable def denoteRotationPhaseGate {n : ℕ} :
    RotationPhaseGate n → UMat (Basis n)
  | .rz target angle => targetBlockUnitary target fun _ => rz angle
  | .ry target angle => targetBlockUnitary target fun _ => ry angle
  | .cnot control target h => denoteCNOT control target h
  | .globalPhase phase => globalPhase phase

/-- Denotation of an `Rz` primitive in the phase-aware language. -/
@[simp]
theorem denoteRotationPhaseGate_rz {n : ℕ} (target : Fin n) (angle : ℝ) :
    denoteRotationPhaseGate (.rz target angle) =
      targetBlockUnitary target (fun _ => rz angle) :=
  rfl

/-- Denotation of an `Ry` primitive in the phase-aware language. -/
@[simp]
theorem denoteRotationPhaseGate_ry {n : ℕ} (target : Fin n) (angle : ℝ) :
    denoteRotationPhaseGate (.ry target angle) =
      targetBlockUnitary target (fun _ => ry angle) :=
  rfl

/-- Denotation of a CNOT primitive in the phase-aware language. -/
@[simp]
theorem denoteRotationPhaseGate_cnot {n : ℕ}
    (control target : Fin n) (h : control ≠ target) :
    denoteRotationPhaseGate (.cnot control target h) = denoteCNOT control target h :=
  rfl

/-- Denotation of an explicit global-phase primitive. -/
@[simp]
theorem denoteRotationPhaseGate_globalPhase {n : ℕ} (phase : Circle) :
    denoteRotationPhaseGate (n := n) (.globalPhase phase) = globalPhase phase :=
  rfl

/-! ## Chronological circuit denotations -/

/-- Denotation of an exact `U(2) + CNOT` circuit. -/
def denoteU2Circuit {n : ℕ} (circuit : U2Circuit n) : UMat (Basis n) :=
  chronologicalDenote denoteU2Gate circuit

/-- The empty exact circuit denotes the identity. -/
@[simp]
theorem denoteU2Circuit_nil {n : ℕ} : denoteU2Circuit ([] : U2Circuit n) = 1 :=
  rfl

/-- A chronological circuit cons places the first gate on the right. -/
@[simp]
theorem denoteU2Circuit_cons {n : ℕ} (gate : U2Gate n) (circuit : U2Circuit n) :
    denoteU2Circuit (gate :: circuit) = denoteU2Circuit circuit * denoteU2Gate gate :=
  rfl

/-- Appending exact circuits composes the later circuit on the left. -/
theorem denoteU2Circuit_append {n : ℕ} (c₁ c₂ : U2Circuit n) :
    denoteU2Circuit (c₁ ++ c₂) = denoteU2Circuit c₂ * denoteU2Circuit c₁ :=
  chronologicalDenote_append denoteU2Gate c₁ c₂

/-- Denotation of an intermediate MCU circuit. -/
def denoteMCUCircuit {n : ℕ} (circuit : MCUCircuit n) : UMat (Basis n) :=
  chronologicalDenote denoteMCU circuit

/-- The empty MCU circuit denotes the identity. -/
@[simp]
theorem denoteMCUCircuit_nil {n : ℕ} : denoteMCUCircuit ([] : MCUCircuit n) = 1 :=
  rfl

/-- A chronological MCU cons places the first gate on the right. -/
@[simp]
theorem denoteMCUCircuit_cons {n : ℕ} (gate : MCU n) (circuit : MCUCircuit n) :
    denoteMCUCircuit (gate :: circuit) = denoteMCUCircuit circuit * denoteMCU gate :=
  rfl

/-- Appending MCU circuits composes the later circuit on the left. -/
theorem denoteMCUCircuit_append {n : ℕ} (c₁ c₂ : MCUCircuit n) :
    denoteMCUCircuit (c₁ ++ c₂) = denoteMCUCircuit c₂ * denoteMCUCircuit c₁ :=
  chronologicalDenote_append denoteMCU c₁ c₂

/-- Denotation of a positive-only MCU circuit. -/
def denotePositiveMCUCircuit {n : ℕ}
    (circuit : PositiveMCUCircuit n) : UMat (Basis n) :=
  chronologicalDenote denotePositiveMCU circuit

/-- The empty positive-only MCU circuit denotes the identity. -/
@[simp]
theorem denotePositiveMCUCircuit_nil {n : ℕ} :
    denotePositiveMCUCircuit ([] : PositiveMCUCircuit n) = 1 :=
  rfl

/-- A chronological positive-MCU cons places the first gate on the right. -/
@[simp]
theorem denotePositiveMCUCircuit_cons {n : ℕ}
    (gate : PositiveMCU n) (circuit : PositiveMCUCircuit n) :
    denotePositiveMCUCircuit (gate :: circuit) =
      denotePositiveMCUCircuit circuit * denotePositiveMCU gate :=
  rfl

/-- Appending positive-only MCU circuits composes the later circuit on the left. -/
theorem denotePositiveMCUCircuit_append {n : ℕ} (c₁ c₂ : PositiveMCUCircuit n) :
    denotePositiveMCUCircuit (c₁ ++ c₂) =
      denotePositiveMCUCircuit c₂ * denotePositiveMCUCircuit c₁ :=
  chronologicalDenote_append denotePositiveMCU c₁ c₂

/-- Denotation of a rotation-only circuit. -/
noncomputable def denoteRotationCircuit {n : ℕ}
    (circuit : RotationCircuit n) : UMat (Basis n) :=
  chronologicalDenote denoteRotationGate circuit

/-- The empty rotation-only circuit denotes the identity. -/
@[simp]
theorem denoteRotationCircuit_nil {n : ℕ} :
    denoteRotationCircuit ([] : RotationCircuit n) = 1 :=
  rfl

/-- A chronological rotation-circuit cons places the first gate on the right. -/
@[simp]
theorem denoteRotationCircuit_cons {n : ℕ}
    (gate : RotationGate n) (circuit : RotationCircuit n) :
    denoteRotationCircuit (gate :: circuit) =
      denoteRotationCircuit circuit * denoteRotationGate gate :=
  rfl

/-- Appending rotation circuits composes the later circuit on the left. -/
theorem denoteRotationCircuit_append {n : ℕ} (c₁ c₂ : RotationCircuit n) :
    denoteRotationCircuit (c₁ ++ c₂) =
      denoteRotationCircuit c₂ * denoteRotationCircuit c₁ :=
  chronologicalDenote_append denoteRotationGate c₁ c₂

/-- Denotation of a rotation circuit with explicit global phases. -/
noncomputable def denoteRotationPhaseCircuit {n : ℕ}
    (circuit : RotationPhaseCircuit n) : UMat (Basis n) :=
  chronologicalDenote denoteRotationPhaseGate circuit

/-- The empty rotation-and-phase circuit denotes the identity. -/
@[simp]
theorem denoteRotationPhaseCircuit_nil {n : ℕ} :
    denoteRotationPhaseCircuit ([] : RotationPhaseCircuit n) = 1 :=
  rfl

/-- A chronological rotation-and-phase cons places the first gate on the right. -/
@[simp]
theorem denoteRotationPhaseCircuit_cons {n : ℕ}
    (gate : RotationPhaseGate n) (circuit : RotationPhaseCircuit n) :
    denoteRotationPhaseCircuit (gate :: circuit) =
      denoteRotationPhaseCircuit circuit * denoteRotationPhaseGate gate :=
  rfl

/-- Appending rotation-and-phase circuits composes the later circuit on the left. -/
theorem denoteRotationPhaseCircuit_append {n : ℕ}
    (c₁ c₂ : RotationPhaseCircuit n) :
    denoteRotationPhaseCircuit (c₁ ++ c₂) =
      denoteRotationPhaseCircuit c₂ * denoteRotationPhaseCircuit c₁ :=
  chronologicalDenote_append denoteRotationPhaseGate c₁ c₂

end QuantumCircuit
