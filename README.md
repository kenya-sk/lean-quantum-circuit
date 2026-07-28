# Quantum Information in Lean

This repository formalizes results from quantum information and quantum
computation in Lean. It is intended to grow into a collection of
kernel-checked definitions, proofs, and verified constructions covering
multiple topics.

## Formalized topics

### Quantum gate decomposition

The current development proves that finite-dimensional complex unitary
matrices can be decomposed and compiled into typed quantum circuits. Its main
results include:

- two-level factorization of arbitrary unitary matrices;
- reindexing the factorization onto a qubit computational basis;
- compilation of two-level unitaries into multi-controlled gates;
- ancilla-free elimination of mixed-control multi-controlled unitaries;
- exact Euler ZYZ decomposition of single-qubit unitaries;
- synthesis into `U(2) + CNOT`, rotation-only up to global phase, and exact
  rotation-plus-phase circuits; and
- exact and projective specifications with kernel-checkable certificates.

See [Gate decomposition](docs/gate-decomposition.md) for the mathematical
conventions, public API, implementation outline, and current limitations.

### Clifford+T approximation

The approximation development adds a finite `H`/`T`/CNOT circuit language,
single-qubit projective density, error-budgeted compilation, and
kernel-checkable approximation certificates. See
[Clifford+T approximation](docs/clifford-t-approximation.md) for the metric,
theorem statements, proof architecture, and Lean API.

## Repository structure

| Path | Purpose |
| --- | --- |
| `QuantumCircuit/Basic.lean` | Unitary matrices and chronological products |
| `QuantumCircuit/PhaseEq.lean` | Equality up to global phase |
| `QuantumCircuit/Approximation.lean` | Operator-norm approximation up to global phase |
| `QuantumCircuit/Matrix/` | Two-level matrices, Givens rotations, and factorization |
| `QuantumCircuit/Circuit/` | Circuit syntax, semantics, and verified compilers |
| `QuantumCircuit/Verification.lean` | Verifiers and certificate types |
| `QuantumCircuit/ApproximationVerification.lean` | Clifford+T approximation certificates |
| `QuantumCircuit/Tests.lean` | Theorem-level regression tests |

The current public import surface is:

```lean
import QuantumCircuit
```

`QuantumCircuit/All.lean` is an alias for the same complete import surface.

## Build and check

The project is pinned to:

- Lean `leanprover/lean4:v4.31.0`
- mathlib `v4.31.0`


```bash
lake exe cache get
lake --wfail build
rg -n --glob '*.lean' '\b(sorry|admit|axiom|unsafe)\b' QuantumCircuit QuantumCircuit.lean
```

Closed examples and API regression tests are stated as theorems in
`QuantumCircuit/Tests.lean`.
