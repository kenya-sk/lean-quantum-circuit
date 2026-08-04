# Clifford+T Approximation

[Back to the repository overview](../README.md) ·
[Exact gate decomposition](gate-decomposition.md)

This document describes the implemented extension from exact synthesis over
arbitrary single-qubit rotations and CNOT to approximate synthesis over the
finite Clifford+T gate set. All theorem names below are part of the checked
Lean development and are available from `import QuantumCircuit`.

## Goal and mathematical conventions

The exact development already provides the projectively correct synthesis

```text
arbitrary n-qubit unitary
→ Rz/Ry/CNOT circuit
```

The next compiler pass replaces every one-qubit rotation by a word over
`H` and `T`, while copying CNOT gates unchanged:

```text
UMat (Basis n)
  → RotationCircuit n
  → CliffordTCircuit n
```

The conventions for basis states, chronological gate lists, and matrix
multiplication remain those of
[`gate-decomposition.md`](gate-decomposition.md). In particular, the
denotation of `[g₁, …, gₘ]` is `Gₘ ⋯ G₁`.

The finite primitive set is `H`, `T`, and CNOT:

```text
H = 1/√2 [[1,  1],
          [1, -1]]

T = diag(1, exp(iπ/4))
```

This is sufficient for Clifford+T. For example, `S = T²`, `Z = T⁴`,
`X = H T⁴ H`, `H⁻¹ = H`, and `T⁻¹ = T⁷`. Thus an inverse primitive is not
needed in the final circuit language, even if inverse words are convenient
during the density proof.

## Why the theorem is projective

Products of `H`, `T`, and CNOT have determinants in a discrete subgroup of
the unit circle. Consequently, they cannot be dense in the full unitary group
with its ordinary operator-norm metric. They are dense only after global
phase is ignored.

This matches the existing `PhaseEq` interface and the physical interpretation
of pure quantum states. The primary approximation predicate is:

```lean
open scoped Matrix.Norms.L2Operator

def ApproxPhaseEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (A B : UMat ι) : Prop :=
  ∃ z : Circle,
    ‖(A : Matrix ι ι ℂ) - (z : ℂ) • (B : Matrix ι ι ℂ)‖ < ε
```

Here the norm is the `L²` operator norm transported to finite matrices by
mathlib. The orientation agrees with `PhaseEq A B`: the first matrix is close
to a phase multiple of the second.

The top-level existence theorem is:

```lean
theorem exists_cliffordT_approximation
    {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ circuit : CliffordTCircuit n,
      ApproxPhaseEq ε (denoteCliffordTCircuit circuit) U
```

A noncomputable witness-selecting wrapper exposes the same result in the
style of the exact synthesis API:

```lean
noncomputable def synthesizeCliffordT
    {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n))
    (ε : ℝ) (hε : 0 < ε) : CliffordTCircuit n

theorem synthesizeCliffordT_correct_upToPhase
    {n : ℕ} (hn : 1 ≤ n) (U : UMat (Basis n))
    (ε : ℝ) (hε : 0 < ε) :
    ApproxPhaseEq ε
      (denoteCliffordTCircuit
        (synthesizeCliffordT hn U ε hε))
      U
```

An operator-norm bound immediately controls the error on every unit state.
The phase witness does not affect measurement probabilities.

## Public API

| Area | Definition | Correctness theorem |
| --- | --- | --- |
| Projective approximation | `ApproxPhaseEq` | Reflexivity, symmetry, phase compatibility, and additive transitivity |
| Clifford+T gates | `hadamard`, `tGate`, `CliffordTGate`, `CliffordTCircuit` | Unitarity and exact matrix identities |
| Clifford+T semantics | `denoteCliffordTGate`, `denoteCliffordTCircuit` | Chronological `nil`, `cons`, and `append` laws |
| Single-qubit density | `HTWord`, `denoteHTWord` | `exists_htWord_approx` |
| Rotation compilation | `compileRotationCircuitToCliffordT` | `compileRotationCircuitToCliffordT_correct` |
| Top-level synthesis | `synthesizeCliffordT` | `synthesizeCliffordT_correct_upToPhase` |
| Certificates | `CliffordTApproximationCertificate` | `CliffordTApproximationCertificate.verify_eq_true` |

The circuit syntax enforces the finite primitive set:

```lean
inductive CliffordTGate (n : ℕ) where
  | h (target : Fin n)
  | t (target : Fin n)
  | cnot (control target : Fin n) (control_ne_target : control ≠ target)

abbrev CliffordTCircuit (n : ℕ) := List (CliffordTGate n)
```

## Proof architecture

### Operator-norm infrastructure

The first layer contains no quantum-specific density argument. It establishes
reusable facts about projective approximation.

Exact phase equivalence must imply approximation at every positive tolerance:

```text
PhaseEq A B ∧ 0 < ε  →  ApproxPhaseEq ε A B
```

The central composition lemma is the additive error bound:

```text
ApproxPhaseEq ε A₁ B₁
→ ApproxPhaseEq δ A₂ B₂
→ ApproxPhaseEq (ε + δ) (A₁ * A₂) (B₁ * B₂)
```

It follows by inserting the two phase witnesses, adding and subtracting the
mixed product, and using the triangle inequality. Multiplication by a unitary
matrix preserves the `L²` operator norm, so no dimension-dependent factor is
introduced.

Induction then gives a telescoping bound for chronological products. A useful
general form assigns a separate nonnegative error budget to every gate and
bounds the circuit error by the sum of those budgets.

### Exact Clifford+T semantics

The matrices for `H` and `T` are packaged as `U2` values, with entrywise
simp lemmas and exact identities for:

- `H * H = 1`;
- `T ^ 8 = 1`;
- `T ^ 2 = S` and `T ^ 4 = Z`; and
- the words used by the density proof and their inverses.

On `n` wires, `H` and `T` can reuse `targetBlockUnitary`; CNOT can reuse
`denoteCNOT`. This keeps the wire discipline and basis convention identical
to the exact synthesis development.

The local-to-global norm lemma is essential. Embedding a one-qubit
approximation on a target wire preserves its error:

```text
‖embed target A - z • embed target B‖ = ‖A - z • B‖
```

Conceptually this is invariance of the operator norm under tensoring with an
identity and reindexing the basis. Proving it once avoids entrywise estimates
whose constants grow with the number of qubits.

### Single-qubit Clifford+T density

This is the mathematically substantial theorem. Its public statement avoids
introducing a quotient topology on unitaries modulo phase:

```lean
theorem exists_htWord_approx
    (U : U2) {ε : ℝ} (hε : 0 < ε) :
    ∃ word : HTWord,
      ApproxPhaseEq ε (denoteHTWord word) U
```

The proof works with the phase-saturated subgroup of `U(2)` represented by
finite `H/T` words and then takes its topological closure. The explicit
15-gate chronological word consisting of five `T,H` pairs followed by five
`T` gates is normalized to a special unitary `hardV`. A checked matrix
calculation proves

```text
hardV = hardQ · Rz(2 hardAlpha) · hardQ⁻¹
cos hardAlpha = 1/4.
```

Niven's theorem shows that `hardAlpha / (2π)` is irrational. Mathlib's
`AddCircle.denseRange_zsmul_coe_iff` then upgrades integer powers of
`hardV` to the complete one-parameter rotation subgroup about that axis.
The projectively available Clifford word `H S H`, with `S = T²`, supplies an
`Rx(π/2)` conjugation and hence a transverse `y`-axis subgroup. Finally, Euler
ZYZ decomposition proves that a closed subgroup containing all global phases
and both conjugated axes is all of `U(2)`. Membership in this closure is
converted directly into the operator-norm approximation theorem above.

This qualitative density result proves existence but supplies neither an
efficient word nor a gate-count bound. A constructive Solovay--Kitaev
development or an exact-synthesis-based algorithm such as Ross--Selinger
should be treated as a later refinement with its own specification.

### Gate-by-gate rotation compilation

Let `m` be the total number of gates in the input rotation circuit. For a
requested total error `ε > 0`, assign every input gate the local budget

```text
δ = ε / (m + 1).
```

The density theorem supplies an `H/T` word within `δ` of each rotation. CNOT
is copied exactly; charging it the same budget makes the circuit induction
uniform, even though its actual contribution is zero. The telescoping lemma
gives

```text
total error < m * δ < ε.
```

Using `m + 1` rather than `m` avoids a separate division-by-zero definition;
the circuit proof still handles the `m = 0` case directly. The compiler
preserves target wires, and no ancillary wires are introduced.

Finally, compose this approximation with
`synthesizeRotation_correct_upToPhase`. Exact phase equivalence from the
existing compiler contributes no error, so the resulting Clifford+T circuit
is within the original budget `ε` of the input unitary.

## Source guide

| File | Responsibility |
| --- | --- |
| `QuantumCircuit/Approximation.lean` | `L²` operator norm, `ApproxPhaseEq`, phase lemmas, and telescoping bounds |
| `QuantumCircuit/Circuit/CliffordT.lean` | `H` and `T`, finite gate syntax, denotation, and exact identities |
| `QuantumCircuit/Circuit/ApproximationEmbedding.lean` | Exact preservation of one-qubit operator-norm error under wire embedding |
| `QuantumCircuit/Circuit/CliffordTDensityAlgebra.lean` | Explicit hard word, angle, axis, and quarter-turn matrix identities |
| `QuantumCircuit/Circuit/CliffordTDensity.lean` | Projective density of one-qubit `H/T` words |
| `QuantumCircuit/Circuit/CompileCliffordT.lean` | Error-budgeted compilation of rotation circuits |
| `QuantumCircuit/Circuit/ApproximateUniversality.lean` | Top-level Clifford+T approximation theorem |
| `QuantumCircuit/ApproximationVerification.lean` | Proof-carrying approximation certificates |

These modules are part of the complete import surface. The main exact
identities, density interface, compiler correctness theorem, top-level result,
and certificate verifier have theorem-level regression examples in
`QuantumCircuit/Tests.lean`.

## Verification and computability

The density theorem is a kernel-checked existence result. Because the
compiler selects a density witness using classical choice,
`synthesizeCliffordT` is `noncomputable`, like several constructions in the
exact development. This is sufficient for approximate universality, but it is
not a numerical synthesis engine.

Likewise, comparing an arbitrary complex target matrix with an exact
Clifford+T denotation in operator norm is not generally an executable
decision procedure. The certificate interface is therefore proof-carrying:

```lean
structure CliffordTApproximationCertificate
    {n : ℕ} (U : UMat (Basis n)) (ε : ℝ) where
  circuit : CliffordTCircuit n
  correct :
    ApproxPhaseEq ε (denoteCliffordTCircuit circuit) U
```

The supplied `verifyCliffordTApproximation` is a noncomputable Boolean
reflection of this proposition using classical decidability; it is not a
floating-point checker. An executable synthesizer and checker would
additionally need exact algebraic representations or certified numerical
enclosures, a terminating search or synthesis algorithm, and proved bounds
connecting the computed error to the mathematical operator norm.

## Implementation status

The qualitative development is complete:

1. `ApproxPhaseEq` and its phase, multiplication, and list-error lemmas;
2. the typed `H/T/CNOT` language and exact semantics;
3. exact preservation of one-qubit error under wire embedding;
4. the standalone projective-density theorem for `H/T` words;
5. gate-by-gate `RotationCircuit` compilation with an explicit error budget;
6. composition with `synthesizeRotation` and proof-carrying certificates.

Replacing classical witness selection by a constructive algorithm with a
verified gate-count bound remains future work.

The density theorem is isolated behind `exists_htWord_approx`. The circuit
compiler and its global error estimate depend only on this interface, so the
qualitative density proof can later be replaced by a constructive synthesis
algorithm without rewriting the circuit-level development.

## Current scope

The implementation establishes qualitative, ancilla-free approximate
universality up to global phase. It does not address:

- an executable Clifford+T synthesis algorithm;
- asymptotic or concrete `T`-count bounds;
- optimal approximation or circuit simplification;
- hardware connectivity constraints;
- exact synthesis of the Clifford+T-representable special cases; or
- floating-point verification.

CNOT gates may connect any two distinct wires, as in the exact development.
