import QuantumCircuit.Basic

/-!
# Quantum-circuit syntax

This module defines the primitive gate languages used by the exact unitary-synthesis
development.  The different output languages have separate inductive types, so their
allowed primitive gates are enforced by the type system.

It also defines an intermediate multi-controlled-unitary language.  Its controls may
be either positive or negative, while `PositiveMCU` represents the positive-only form
used by the ancilla-free elimination pass.

This module contains syntax only; matrix denotations are defined separately.
-/

namespace QuantumCircuit

/-! ## Arbitrary one-qubit unitaries and CNOT -/

/-- A primitive gate in the exact `U(2) + CNOT` circuit language. -/
inductive U2Gate (n : ℕ) where
  /-- Apply an arbitrary two-dimensional unitary to `target`. -/
  | single (target : Fin n) (block : U2)
  /-- Apply CNOT with distinct control and target wires. -/
  | cnot (control target : Fin n) (control_ne_target : control ≠ target)

/-- A `U(2) + CNOT` circuit, listed from earliest to latest gate. -/
abbrev U2Circuit (n : ℕ) := List (U2Gate n)

namespace U2Gate

/-- The target wire of a `U2Gate`. -/
def target : U2Gate n → Fin n
  | .single target _ => target
  | .cnot _ target _ => target

/-- The optional control wire of a `U2Gate`; single-qubit gates have none. -/
def control? : U2Gate n → Option (Fin n)
  | .single _ _ => none
  | .cnot control _ _ => some control

@[simp] theorem target_single (target : Fin n) (block : U2) :
    (U2Gate.single target block).target = target := rfl

@[simp] theorem target_cnot (control target : Fin n) (h : control ≠ target) :
    (U2Gate.cnot control target h).target = target := rfl

@[simp] theorem control?_single (target : Fin n) (block : U2) :
    (U2Gate.single target block).control? = none := rfl

@[simp] theorem control?_cnot (control target : Fin n) (h : control ≠ target) :
    (U2Gate.cnot control target h).control? = some control := rfl

end U2Gate

/-! ## Rotation-only circuits -/

/-- A primitive gate in the `Rz`, `Ry`, and CNOT circuit language. -/
inductive RotationGate (n : ℕ) where
  /-- A rotation about the `z` axis on `target`. -/
  | rz (target : Fin n) (angle : ℝ)
  /-- A rotation about the `y` axis on `target`. -/
  | ry (target : Fin n) (angle : ℝ)
  /-- A CNOT with distinct control and target wires. -/
  | cnot (control target : Fin n) (control_ne_target : control ≠ target)

/-- A rotation circuit, listed from earliest to latest gate. -/
abbrev RotationCircuit (n : ℕ) := List (RotationGate n)

namespace RotationGate

/-- The target wire of a rotation-language gate. -/
def target : RotationGate n → Fin n
  | .rz target _ => target
  | .ry target _ => target
  | .cnot _ target _ => target

/-- The optional control wire of a rotation-language gate. -/
def control? : RotationGate n → Option (Fin n)
  | .rz _ _ => none
  | .ry _ _ => none
  | .cnot control _ _ => some control

end RotationGate

/-! ## Rotation circuits with an explicit global phase -/

/-- A primitive gate in the exact rotation circuit language with global phase. -/
inductive RotationPhaseGate (n : ℕ) where
  /-- A rotation about the `z` axis on `target`. -/
  | rz (target : Fin n) (angle : ℝ)
  /-- A rotation about the `y` axis on `target`. -/
  | ry (target : Fin n) (angle : ℝ)
  /-- A CNOT with distinct control and target wires. -/
  | cnot (control target : Fin n) (control_ne_target : control ≠ target)
  /-- Multiply the whole state by the unit complex number `phase`. -/
  | globalPhase (phase : Circle)

/-- A rotation-and-phase circuit, listed from earliest to latest gate. -/
abbrev RotationPhaseCircuit (n : ℕ) := List (RotationPhaseGate n)

namespace RotationGate

/-- Include a rotation-language gate into the language that also permits global phases. -/
def toRotationPhaseGate : RotationGate n → RotationPhaseGate n
  | .rz target angle => .rz target angle
  | .ry target angle => .ry target angle
  | .cnot control target h => .cnot control target h

@[simp] theorem toRotationPhaseGate_rz (target : Fin n) (angle : ℝ) :
    (RotationGate.rz target angle).toRotationPhaseGate =
      RotationPhaseGate.rz target angle := rfl

@[simp] theorem toRotationPhaseGate_ry (target : Fin n) (angle : ℝ) :
    (RotationGate.ry target angle).toRotationPhaseGate =
      RotationPhaseGate.ry target angle := rfl

@[simp] theorem toRotationPhaseGate_cnot
    (control target : Fin n) (h : control ≠ target) :
    (RotationGate.cnot control target h).toRotationPhaseGate =
      RotationPhaseGate.cnot control target h := rfl

end RotationGate

namespace RotationCircuit

/-- Include a rotation circuit into the language that also permits global phases. -/
def toRotationPhaseCircuit (circuit : RotationCircuit n) : RotationPhaseCircuit n :=
  circuit.map RotationGate.toRotationPhaseGate

@[simp] theorem toRotationPhaseCircuit_nil :
    toRotationPhaseCircuit ([] : RotationCircuit n) = [] := rfl

@[simp] theorem toRotationPhaseCircuit_cons (gate : RotationGate n)
    (circuit : RotationCircuit n) :
    toRotationPhaseCircuit (gate :: circuit) =
      gate.toRotationPhaseGate :: toRotationPhaseCircuit circuit := rfl

@[simp] theorem toRotationPhaseCircuit_append
    (left right : RotationCircuit n) :
    toRotationPhaseCircuit (left ++ right) =
      toRotationPhaseCircuit left ++ toRotationPhaseCircuit right := by
  simp [toRotationPhaseCircuit]

@[simp] theorem length_toRotationPhaseCircuit (circuit : RotationCircuit n) :
    (toRotationPhaseCircuit circuit).length = circuit.length := by
  simp [toRotationPhaseCircuit]

end RotationCircuit

/-! ## Intermediate multi-controlled unitaries -/

/-- A positive or negative control condition on one wire. -/
@[ext]
structure ControlLiteral (n : ℕ) where
  /-- The controlled wire. -/
  wire : Fin n
  /-- The bit value which enables the controlled gate. -/
  expected : Bool
deriving DecidableEq, Repr

namespace ControlLiteral

/-- A positive control, enabled when `wire` contains `true`. -/
def positive (wire : Fin n) : ControlLiteral n :=
  ⟨wire, true⟩

/-- A negative control, enabled when `wire` contains `false`. -/
def negative (wire : Fin n) : ControlLiteral n :=
  ⟨wire, false⟩

@[simp] theorem positive_wire (wire : Fin n) : (positive wire).wire = wire := rfl

@[simp] theorem positive_expected (wire : Fin n) : (positive wire).expected = true := rfl

@[simp] theorem negative_wire (wire : Fin n) : (negative wire).wire = wire := rfl

@[simp] theorem negative_expected (wire : Fin n) : (negative wire).expected = false := rfl

end ControlLiteral

/--
An intermediate multi-controlled one-qubit unitary.

The controls occupy pairwise distinct wires, and the target is not a control.  An empty
control list therefore represents an ordinary single-qubit gate.
-/
structure MCU (n : ℕ) where
  /-- Positive and negative control literals. -/
  controls : List (ControlLiteral n)
  /-- No wire occurs in the control list more than once. -/
  controls_nodup : (controls.map ControlLiteral.wire).Nodup
  /-- The wire on which `block` acts. -/
  target : Fin n
  /-- The target wire is not controlled. -/
  target_not_control : target ∉ controls.map ControlLiteral.wire
  /-- The one-qubit unitary applied when every control literal is satisfied. -/
  block : U2

/-- A multi-controlled-unitary circuit, listed from earliest to latest gate. -/
abbrev MCUCircuit (n : ℕ) := List (MCU n)

namespace MCU

/-- The control wires of an intermediate multi-controlled gate. -/
def controlWires (gate : MCU n) : List (Fin n) :=
  gate.controls.map ControlLiteral.wire

/-- The number of controls on an intermediate multi-controlled gate. -/
def arity (gate : MCU n) : ℕ :=
  gate.controls.length

/-- Every control of `gate` is positive. -/
def IsPositive (gate : MCU n) : Prop :=
  ∀ literal ∈ gate.controls, literal.expected = true

/-- Regard a one-qubit unitary as an MCU with no controls. -/
def single (target : Fin n) (block : U2) : MCU n where
  controls := []
  controls_nodup := by simp
  target := target
  target_not_control := by simp
  block := block

/-- Construct an MCU with one positive or negative control. -/
def controlled (control target : Fin n) (control_ne_target : control ≠ target)
    (expected : Bool) (block : U2) : MCU n where
  controls := [⟨control, expected⟩]
  controls_nodup := by simp
  target := target
  target_not_control := by simpa [control_ne_target] using control_ne_target.symm
  block := block

@[simp] theorem controlWires_eq (gate : MCU n) :
    gate.controlWires = gate.controls.map ControlLiteral.wire := rfl

@[simp] theorem length_controlWires (gate : MCU n) :
    gate.controlWires.length = gate.arity := by
  simp [controlWires, arity]

theorem controlWires_nodup (gate : MCU n) : gate.controlWires.Nodup :=
  gate.controls_nodup

theorem target_not_mem_controlWires (gate : MCU n) :
    gate.target ∉ gate.controlWires :=
  gate.target_not_control

@[simp] theorem arity_single (target : Fin n) (block : U2) :
    (single target block).arity = 0 := rfl

@[simp] theorem isPositive_single (target : Fin n) (block : U2) :
    (single target block).IsPositive := by
  simp [IsPositive, single]

@[simp] theorem arity_controlled (control target : Fin n)
    (h : control ≠ target) (expected : Bool) (block : U2) :
    (controlled control target h expected block).arity = 1 := rfl

@[simp] theorem isPositive_controlled_iff (control target : Fin n)
    (h : control ≠ target) (expected : Bool) (block : U2) :
    (controlled control target h expected block).IsPositive ↔ expected = true := by
  simp [IsPositive, controlled]

end MCU

/-!
## Positive-only multi-controlled unitaries

This is an independent structure rather than a subtype of `MCU`.  Consequently a
recursive compiler can consume its list of positive control wires directly, without
carrying proofs that each `ControlLiteral.expected` field is `true`.
-/

/-- A multi-controlled unitary whose controls are positive by construction. -/
structure PositiveMCU (n : ℕ) where
  /-- Wires which must contain `true` for the gate to fire. -/
  controls : List (Fin n)
  /-- No control wire occurs more than once. -/
  controls_nodup : controls.Nodup
  /-- The wire on which `block` acts. -/
  target : Fin n
  /-- The target is not one of the controls. -/
  target_not_control : target ∉ controls
  /-- The one-qubit unitary applied when all controls are true. -/
  block : U2

/-- A positive-only MCU circuit, listed from earliest to latest gate. -/
abbrev PositiveMCUCircuit (n : ℕ) := List (PositiveMCU n)

namespace PositiveMCU

/-- The number of positive controls. -/
def arity (gate : PositiveMCU n) : ℕ :=
  gate.controls.length

/-- Regard a one-qubit unitary as a positive MCU with no controls. -/
def single (target : Fin n) (block : U2) : PositiveMCU n where
  controls := []
  controls_nodup := by simp
  target := target
  target_not_control := by simp
  block := block

/-- Construct a positive MCU with one control. -/
def controlled (control target : Fin n) (control_ne_target : control ≠ target)
    (block : U2) : PositiveMCU n where
  controls := [control]
  controls_nodup := by simp
  target := target
  target_not_control := by simpa [control_ne_target] using control_ne_target.symm
  block := block

/-- Forget that all controls are positive, producing an intermediate `MCU`. -/
def toMCU (gate : PositiveMCU n) : MCU n where
  controls := gate.controls.map ControlLiteral.positive
  controls_nodup := by
    simpa [List.map_map, Function.comp_def] using gate.controls_nodup
  target := gate.target
  target_not_control := by
    simpa [List.map_map, Function.comp_def] using gate.target_not_control
  block := gate.block

@[simp] theorem arity_single (target : Fin n) (block : U2) :
    (single target block).arity = 0 := rfl

@[simp] theorem arity_controlled (control target : Fin n)
    (h : control ≠ target) (block : U2) :
    (controlled control target h block).arity = 1 := rfl

@[simp] theorem toMCU_controls (gate : PositiveMCU n) :
    gate.toMCU.controls = gate.controls.map ControlLiteral.positive := rfl

@[simp] theorem toMCU_target (gate : PositiveMCU n) :
    gate.toMCU.target = gate.target := rfl

@[simp] theorem toMCU_block (gate : PositiveMCU n) :
    gate.toMCU.block = gate.block := rfl

@[simp] theorem toMCU_arity (gate : PositiveMCU n) :
    gate.toMCU.arity = gate.arity := by
  simp [MCU.arity, arity, toMCU]

@[simp] theorem toMCU_isPositive (gate : PositiveMCU n) :
    gate.toMCU.IsPositive := by
  simp [MCU.IsPositive, toMCU]

end PositiveMCU

end QuantumCircuit
