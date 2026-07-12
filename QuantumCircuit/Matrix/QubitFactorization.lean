import QuantumCircuit.Matrix.Factorization
import QuantumCircuit.Matrix.ReindexBasis

/-!
# Two-level factorization on computational qubit bases

This module transports the finite-coordinate factorization along
`basisFinEquiv n : Basis n ≃ Fin (2 ^ n)`.  The finite factor list remains in
chronological order; reindexing is pushed through the chronological denotation
before the result is transported back to bit-vector basis states.
-/

namespace QuantumCircuit

/-- A nonempty qubit register has at least two computational basis states. -/
theorem two_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  calc
    2 = 2 ^ 1 := by simp
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn

/--
Factor a unitary on `Basis n` into computational-basis two-level gates.

The matrix is first reindexed to `Fin (2 ^ n)`, factored there, and each finite
two-level factor is then converted back with `QubitTwoLevel.ofFinTwoLevel`.
-/
noncomputable def factorQubitTwoLevel {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) : List (QubitTwoLevel n) :=
  (factorTwoLevel (two_le_two_pow hn)
      (UMat.reindex (basisFinEquiv n) U)).map QubitTwoLevel.ofFinTwoLevel

/-- The chronological denotation of `factorQubitTwoLevel` is the input unitary. -/
theorem factorQubitTwoLevel_correct {n : ℕ} (hn : 1 ≤ n)
    (U : UMat (Basis n)) :
    denoteQubitTwoLevelList (factorQubitTwoLevel hn U) = U := by
  unfold factorQubitTwoLevel
  rw [← reindex_denoteTwoLevelList,
    factorTwoLevel_correct,
    UMat.reindex_symm_reindex]

end QuantumCircuit
