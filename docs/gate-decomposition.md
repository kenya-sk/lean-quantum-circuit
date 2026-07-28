# Quantum Gate Decomposition

[Back to the repository overview](../README.md)

This development formalizes the two-level decomposition of
finite-dimensional complex unitary matrices and its verified compilation into
quantum circuits.

## Mathematical conventions

- States are column vectors and matrices act from the left.
- Time advances from left to right in a circuit list.
- The denotation of `[g₁, …, gₘ]` is `Gₘ ⋯ G₁`.
- Computational bits use `false ↔ 0` and `true ↔ 1`.
- The rotation convention is

  ```text
  Rz θ = diag(exp(-iθ/2), exp(iθ/2))
  Ry θ = [[cos(θ/2), -sin(θ/2)],
          [sin(θ/2),  cos(θ/2)]]
  ```

- `basisFinEquiv` uses the enumeration supplied by `Fintype.equivFin`, so the
  endian order is not part of the public specification. The bit on wire `q`
  is always `x q`.

## Main results

The implementation provides:

- `UMat`, `U2`, `Basis`, chronological products, and basis reindexing;
- global-phase equivalence `PhaseEq` and `globalPhase`;
- the structure, embedding, inverse, and chronological denotation of
  two-level unitaries;
- complex Givens rotations defined without angles;
- first-column elimination and dimension-inductive two-level factorization
  for every `d ≥ 2`;
- reindexing of the factorization onto a qubit basis;
- typed circuit languages and semantics for `U2 + CNOT`, rotations, global
  phase, and multi-controlled unitaries;
- Gray paths, two-level-to-MCU conjugation, and negative-control
  normalization;
- unitary square roots constructed by continuous functional calculus;
- an exact Euler ZYZ decomposition of single-qubit unitaries;
- exact decomposition of a singly controlled `U(2)` gate into `U2 + CNOT`;
- compilers from `U2` circuits to rotation-only and
  rotation-plus-global-phase circuits; and
- exact and projective verifiers with kernel-checkable certificate types.

## Public API

| Area | Definition | Correctness theorem |
| --- | --- | --- |
| General two-level factorization | `factorTwoLevel` | `factorTwoLevel_correct` |
| Qubit-basis two-level factorization | `factorQubitTwoLevel` | `factorQubitTwoLevel_correct` |
| Two-level to MCU compilation | `compileTwoLevelListToMCU` | `compileTwoLevelListToMCU_correct` |
| Positive and mixed-control MCU elimination | `compilePositiveMCU`, `compileMCU`, `compileMCUCircuit` | Corresponding `_correct` theorems |
| Single-qubit Euler data | `eulerZYZ` | `exists_euler_zyz`, `eulerZYZ_correct` |
| Rotation compilation | `compileU2CircuitToRotation`, `compileU2CircuitToRotationExact` | `compileU2CircuitToRotation_correct_upToPhase`, `compileU2CircuitToRotationExact_correct` |
| Top-level synthesis | `synthesizeU2CNOT`, `synthesizeRotation`, `synthesizeRotationExact` | `synthesizeU2CNOT_correct`, `synthesizeRotation_correct_upToPhase`, `synthesizeRotationExact_correct` |

The top-level `synthesizeU2CNOT` construction composes

```text
factorQubitTwoLevel
→ compileTwoLevelListToMCU
→ compileMCUCircuit
```

Its output is a `U2Circuit n` containing only single-qubit `U(2)` gates and
CNOT gates on the original `n` wires. `synthesizeRotation` produces only `Rz`,
`Ry`, and CNOT gates and is `PhaseEq` to its input.
`synthesizeRotationExact` additionally uses `GlobalPhase` and has denotation
exactly equal to its input.

## Implementation outline

### First-column Givens factorization

`Matrix/Factorization.lean` embeds angle-free complex Givens blocks at
`(0, q)` and multiplies them from the left to eliminate the non-leading
entries of the first column. The proof combines nonnegativity of the leading
entry with unitarity to show that the resulting first column and first row
are both the standard basis vector `e₀`.

The remaining tail block is extracted as a smaller unitary. Its recursively
computed factorization is lifted back to the original dimension and composed
with the reversed inverses of the elimination gates. This dimension induction
establishes

```text
denoteTwoLevelList (factorTwoLevel hd U) = U
```

for every dimension `d ≥ 2`. The qubit version reindexes through
`basisFinEquiv : Basis n ≃ Fin (2 ^ n)` and transports the result back.

### Ancilla-free multi-control elimination

Negative controls are first normalized to positive controls by conjugation
with X gates. A gate with no controls becomes a single-qubit gate, and a gate
with one control uses the proved singly controlled `U(2)` decomposition.

For two or more controls, write the controls as `b :: R` and let
`V := unitarySqrt U`, where `V * V = U`. The compiler recursively emits the
following chronological sequence:

```text
b-controlled V on target
R-controlled X on b
b-controlled V⁻¹ on target
R-controlled X on b
R-controlled V on target
```

`unitarySqrt` selects complex square roots on the finite spectrum and applies
continuous functional calculus. The resulting square root is proved unitary
and its square is exactly `U`. Recursion decreases the length of the control
list, and every output remains in the same `U2Circuit n`, so no ancillary
wires are introduced.

The theorems `compilePositiveMCU_correct`, `compileMCU_correct`, and
`compileMCUCircuit_correct` state exact equality of denotations.

### Euler ZYZ decomposition

`Circuit/EulerZYZ.lean` chooses a unit-circle square root `z` of `det U` and
normalizes

```text
S = z⁻¹ • U
```

so that `det S = 1`. From `adjugate S = star S`, the proof derives the
component form of `SU(2)`. For `a = S₀₀`, `b = S₀₁`,
`p = arg a`, and `q = arg (-b)`, it defines

```text
β = 2 arccos ‖a‖
α = -(p + q)
γ = q - p
```

Polar reconstruction and entrywise matrix calculations then establish

```text
U = z • (Rz α * Ry β * Rz γ)
```

The polar lemma remains valid when a component is zero, so no separate zero
case is needed. The chronological rotation list is `[Rz γ, Ry β, Rz α]`.
The projective compiler omits `z`; the exact compiler emits `GlobalPhase z`
first.

## Source guide

| Files | Responsibility |
| --- | --- |
| `QuantumCircuit/Basic.lean`, `QuantumCircuit/PhaseEq.lean` | Unitary matrices, chronological products, and global-phase equality |
| `QuantumCircuit/Matrix/Givens.lean`, `QuantumCircuit/Matrix/Factorization.lean` | Complex Givens rotations and general-dimensional two-level factorization |
| `QuantumCircuit/Matrix/ReindexBasis.lean`, `QuantumCircuit/Matrix/QubitFactorization.lean` | Reindexing onto the computational basis |
| `QuantumCircuit/Circuit/Syntax.lean`, `QuantumCircuit/Circuit/Semantics.lean`, `QuantumCircuit/Circuit/Basis.lean` | Primitive circuit types and denotations |
| `QuantumCircuit/Circuit/GrayPath.lean`, `QuantumCircuit/Circuit/CompileTwoLevel.lean` | Gray-path compilation from two-level unitaries to MCUs |
| `QuantumCircuit/Circuit/NegativeControls.lean`, `QuantumCircuit/Circuit/ControlledU.lean`, `QuantumCircuit/Circuit/UnitarySqrt.lean`, `QuantumCircuit/Circuit/CompileMCU.lean` | Negative controls, controlled-U, and ancilla-free MCU elimination |
| `QuantumCircuit/Circuit/Rotations.lean`, `QuantumCircuit/Circuit/EulerZYZ.lean`, `QuantumCircuit/Circuit/CompileRotation.lean` | Rotation conventions, Euler decomposition, and rotation compilation |
| `QuantumCircuit/Circuit/Universality.lean` | Three top-level synthesis constructions and their correctness proofs |
| `QuantumCircuit/Verification.lean`, `QuantumCircuit/Tests.lean` | Verifiers, certificates, and theorem-level regression tests |

The complete public import is:

```lean
import QuantumCircuit
```

## Verification and noncomputability

Equality of arbitrary real or complex entries is not decidable by a general
executable procedure. Consequently, `verifyU2Exact`,
`verifyRotationExact`, `verifyRotationUpToPhase`, and
`verifyRotationWithPhaseWitness` are `noncomputable` functions using
classical decidability. Supplying an explicit phase witness does not make
equality of arbitrary complex matrices computational.

Each verifier has a complete specification theorem of the form

```text
verify ... = true ↔ specification
```

The specification predicates are `ExactEquivalentU2`,
`ExactEquivalentRotationPhase`, and `ProjectivelyEquivalentRotation`.
The proof bundles are `U2DecompositionCertificate`,
`RotationDecompositionCertificate`, and
`RotationExactDecompositionCertificate`. Their synthesis wrappers are
`synthesizeU2CNOTCertificate`, `synthesizeRotationCertificate`, and
`synthesizeRotationExactCertificate`.

The guarantee comes from the proposition and the certificate proof field
checked by the Lean kernel. These verifiers must not be treated as numerical
checkers for circuits with arbitrary complex entries.

There are other deliberately noncomputable choices:

- `unitarySqrt` chooses square roots on a finite spectrum;
- the public `eulerZYZ` chooses Euler data from an existence theorem; and
- projective certificates choose a phase witness from `PhaseEq`.

Compilers, synthesis functions, and certificate constructors that depend on
these choices are therefore also `noncomputable`. This does not weaken their
logical existence or correctness results, but it means that the development
does not provide a numerical synthesis engine.

## Current scope

The exact-synthesis development in this document does not address:

- gate-count optimization;
- hardware topology;
- floating-point verification.

Approximation over the finite Clifford+T gate set is implemented as a
separate compiler layer and is described in
[Clifford+T approximation](clifford-t-approximation.md).

CNOT gates may connect any two distinct wires.
