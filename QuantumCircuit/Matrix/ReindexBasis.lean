import QuantumCircuit.Circuit.Basis
import QuantumCircuit.Matrix.TwoLevel

/-!
# Reindexing two-level gates onto computational bases

This module transports two-level unitaries between the finite coordinate type
`Fin (2 ^ n)` and the computational basis `Basis n`.  The transport uses
`basisFinEquiv`; consequently it deliberately makes no endian-order promise
beyond the enumeration documented by that equivalence.
-/

namespace QuantumCircuit

/-! ## Reindexing chronological products -/

namespace UMat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Reindexing in one direction and then back leaves a unitary unchanged. -/
@[simp]
theorem reindex_symm_reindex (e : ι ≃ κ) (U : UMat ι) :
    reindex e.symm (reindex e U) = U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  simp

/-- Reindexing back and then forward leaves a unitary unchanged. -/
@[simp]
theorem reindex_reindex_symm (e : ι ≃ κ) (U : UMat κ) :
    reindex e (reindex e.symm U) = U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  simp

/-- Reindexing commutes with the star operation on unitary matrices. -/
@[simp]
theorem reindex_star (e : ι ≃ κ) (U : UMat ι) :
    reindex e (star U) = star (reindex e U) := by
  simpa only [Unitary.star_eq_inv] using reindex_inv e U

/-- Reindexing preserves a chronological product of unitary matrices. -/
theorem reindex_chronologicalProduct (e : ι ≃ κ) (matrices : List (UMat ι)) :
    reindex e (chronologicalProduct matrices) =
      chronologicalProduct (matrices.map (reindex e)) := by
  induction matrices with
  | nil => simp
  | cons U matrices ih => simp [ih]

/-- Reindexing may be pushed through a chronological gate denotation. -/
theorem reindex_chronologicalDenote {G : Type*} (e : ι ≃ κ)
    (denote : G → UMat ι) (gates : List G) :
    reindex e (chronologicalDenote denote gates) =
      chronologicalDenote (fun gate => reindex e (denote gate)) gates := by
  induction gates with
  | nil => simp
  | cons gate gates ih => simp [ih]

end UMat

/-! ## Two-level gates indexed by bit strings -/

/-- A two-level unitary acting on two distinct computational basis states.

Index `0` of `block` corresponds to `x`, and index `1` corresponds to `y`.
-/
@[ext]
structure QubitTwoLevel (n : ℕ) where
  /-- Computational basis state corresponding to block index `0`. -/
  x : Basis n
  /-- Computational basis state corresponding to block index `1`. -/
  y : Basis n
  /-- The two active computational basis states are distinct. -/
  hxy : x ≠ y
  /-- The active two-dimensional unitary block. -/
  block : U2

namespace QubitTwoLevel

/-- Convert a computational-basis two-level gate to finite coordinates. -/
noncomputable def toFinTwoLevel {n : ℕ} (g : QubitTwoLevel n) :
    TwoLevel (2 ^ n) where
  i := basisFinEquiv n g.x
  j := basisFinEquiv n g.y
  hij := fun h => g.hxy ((basisFinEquiv n).injective h)
  block := g.block

/-- Convert a finite-coordinate two-level gate to computational-basis indices. -/
noncomputable def ofFinTwoLevel {n : ℕ} (g : TwoLevel (2 ^ n)) :
    QubitTwoLevel n where
  x := (basisFinEquiv n).symm g.i
  y := (basisFinEquiv n).symm g.j
  hxy := fun h => g.hij ((basisFinEquiv n).symm.injective h)
  block := g.block

/-- The first active coordinate of `toFinTwoLevel`. -/
@[simp]
theorem toFinTwoLevel_i {n : ℕ} (g : QubitTwoLevel n) :
    g.toFinTwoLevel.i = basisFinEquiv n g.x :=
  rfl

/-- The second active coordinate of `toFinTwoLevel`. -/
@[simp]
theorem toFinTwoLevel_j {n : ℕ} (g : QubitTwoLevel n) :
    g.toFinTwoLevel.j = basisFinEquiv n g.y :=
  rfl

/-- `toFinTwoLevel` preserves the active block. -/
@[simp]
theorem toFinTwoLevel_block {n : ℕ} (g : QubitTwoLevel n) :
    g.toFinTwoLevel.block = g.block :=
  rfl

/-- The first active basis state of `ofFinTwoLevel`. -/
@[simp]
theorem ofFinTwoLevel_x {n : ℕ} (g : TwoLevel (2 ^ n)) :
    (ofFinTwoLevel g).x = (basisFinEquiv n).symm g.i :=
  rfl

/-- The second active basis state of `ofFinTwoLevel`. -/
@[simp]
theorem ofFinTwoLevel_y {n : ℕ} (g : TwoLevel (2 ^ n)) :
    (ofFinTwoLevel g).y = (basisFinEquiv n).symm g.j :=
  rfl

/-- `ofFinTwoLevel` preserves the active block. -/
@[simp]
theorem ofFinTwoLevel_block {n : ℕ} (g : TwoLevel (2 ^ n)) :
    (ofFinTwoLevel g).block = g.block :=
  rfl

/-- Converting a computational-basis gate to finite coordinates and back is identity. -/
@[simp]
theorem ofFinTwoLevel_toFinTwoLevel {n : ℕ} (g : QubitTwoLevel n) :
    ofFinTwoLevel g.toFinTwoLevel = g := by
  ext <;> simp

/-- Converting a finite-coordinate gate to the computational basis and back is identity. -/
@[simp]
theorem toFinTwoLevel_ofFinTwoLevel {n : ℕ} (g : TwoLevel (2 ^ n)) :
    (ofFinTwoLevel g).toFinTwoLevel = g := by
  cases g
  simp [toFinTwoLevel, ofFinTwoLevel]

/-- Computational-basis and finite-coordinate two-level gates are equivalent. -/
noncomputable def qubitTwoLevelEquiv (n : ℕ) :
    QubitTwoLevel n ≃ TwoLevel (2 ^ n) where
  toFun := toFinTwoLevel
  invFun := ofFinTwoLevel
  left_inv := ofFinTwoLevel_toFinTwoLevel
  right_inv := toFinTwoLevel_ofFinTwoLevel

/-- Embed a computational-basis two-level gate as a unitary on `Basis n`. -/
noncomputable def toUnitary {n : ℕ} (g : QubitTwoLevel n) : UMat (Basis n) :=
  UMat.reindex (basisFinEquiv n).symm g.toFinTwoLevel.toUnitary

/-- The `(x,x)` entry of an embedded computational-basis two-level gate. -/
@[simp]
theorem toUnitary_apply_xx {n : ℕ} (g : QubitTwoLevel n) :
    g.toUnitary g.x g.x = g.block 0 0 := by
  change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.x)
    (basisFinEquiv n g.x) = g.block 0 0
  simpa only [toFinTwoLevel_i, toFinTwoLevel_block] using
    g.toFinTwoLevel.toUnitary_apply_ii

/-- The `(x,y)` entry of an embedded computational-basis two-level gate. -/
@[simp]
theorem toUnitary_apply_xy {n : ℕ} (g : QubitTwoLevel n) :
    g.toUnitary g.x g.y = g.block 0 1 := by
  change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.x)
    (basisFinEquiv n g.y) = g.block 0 1
  simpa only [toFinTwoLevel_i, toFinTwoLevel_j, toFinTwoLevel_block] using
    g.toFinTwoLevel.toUnitary_apply_ij

/-- The `(y,x)` entry of an embedded computational-basis two-level gate. -/
@[simp]
theorem toUnitary_apply_yx {n : ℕ} (g : QubitTwoLevel n) :
    g.toUnitary g.y g.x = g.block 1 0 := by
  change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.y)
    (basisFinEquiv n g.x) = g.block 1 0
  simpa only [toFinTwoLevel_i, toFinTwoLevel_j, toFinTwoLevel_block] using
    g.toFinTwoLevel.toUnitary_apply_ji

/-- The `(y,y)` entry of an embedded computational-basis two-level gate. -/
@[simp]
theorem toUnitary_apply_yy {n : ℕ} (g : QubitTwoLevel n) :
    g.toUnitary g.y g.y = g.block 1 1 := by
  change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.y)
    (basisFinEquiv n g.y) = g.block 1 1
  simpa only [toFinTwoLevel_j, toFinTwoLevel_block] using
    g.toFinTwoLevel.toUnitary_apply_jj

/-- Outside its active pair, a computational-basis two-level gate is the identity. -/
theorem toUnitary_apply_outside {n : ℕ} (g : QubitTwoLevel n)
    (k l : Basis n) (hkx : k ≠ g.x) (hky : k ≠ g.y) :
    g.toUnitary k l = if k = l then 1 else 0 := by
  have hki : basisFinEquiv n k ≠ g.toFinTwoLevel.i := by
    intro h
    apply hkx
    apply (basisFinEquiv n).injective
    simpa only [toFinTwoLevel_i] using h
  have hkj : basisFinEquiv n k ≠ g.toFinTwoLevel.j := by
    intro h
    apply hky
    apply (basisFinEquiv n).injective
    simpa only [toFinTwoLevel_j] using h
  simpa only [toUnitary, UMat.reindex_apply, Equiv.symm_symm,
      (basisFinEquiv n).apply_eq_iff_eq] using
    g.toFinTwoLevel.toUnitary_apply_outside
      (basisFinEquiv n k) (basisFinEquiv n l) hki hkj

/-- Reindexing `toUnitary` back to finite coordinates recovers the finite gate. -/
@[simp]
theorem reindex_toUnitary {n : ℕ} (g : QubitTwoLevel n) :
    UMat.reindex (basisFinEquiv n) g.toUnitary = g.toFinTwoLevel.toUnitary := by
  simp [toUnitary]

/-- The unitary of a converted finite gate is its finite unitary reindexed to bit strings. -/
@[simp]
theorem toUnitary_ofFinTwoLevel {n : ℕ} (g : TwoLevel (2 ^ n)) :
    (ofFinTwoLevel g).toUnitary =
      UMat.reindex (basisFinEquiv n).symm g.toUnitary := by
  simp [toUnitary]

end QubitTwoLevel

/-! ## Lists of computational-basis two-level gates -/

/-- Denotation of a time-ordered list of computational-basis two-level gates. -/
noncomputable def denoteQubitTwoLevelList {n : ℕ}
    (gates : List (QubitTwoLevel n)) : UMat (Basis n) :=
  chronologicalDenote QubitTwoLevel.toUnitary gates

/-- The empty computational-basis two-level gate list denotes the identity. -/
@[simp]
theorem denoteQubitTwoLevelList_nil {n : ℕ} :
    denoteQubitTwoLevelList ([] : List (QubitTwoLevel n)) = 1 :=
  rfl

/-- Appending computational-basis two-level lists composes the second on the left. -/
theorem denoteQubitTwoLevelList_append {n : ℕ}
    (first second : List (QubitTwoLevel n)) :
    denoteQubitTwoLevelList (first ++ second) =
      denoteQubitTwoLevelList second * denoteQubitTwoLevelList first :=
  chronologicalDenote_append QubitTwoLevel.toUnitary first second

/-- Reindex a finite-coordinate two-level denotation onto the computational basis.

This is the transport lemma used to turn a factorization over `Fin (2 ^ n)`
into a factorization over `Basis n`.
-/
theorem reindex_denoteTwoLevelList {n : ℕ}
    (gates : List (TwoLevel (2 ^ n))) :
    UMat.reindex (basisFinEquiv n).symm (denoteTwoLevelList gates) =
      denoteQubitTwoLevelList (gates.map QubitTwoLevel.ofFinTwoLevel) := by
  rw [denoteTwoLevelList, UMat.reindex_chronologicalDenote]
  simp [denoteQubitTwoLevelList, chronologicalDenote, List.map_map,
    Function.comp_def]

/-- Reindex a computational-basis two-level denotation to finite coordinates. -/
theorem reindex_denoteQubitTwoLevelList {n : ℕ}
    (gates : List (QubitTwoLevel n)) :
    UMat.reindex (basisFinEquiv n) (denoteQubitTwoLevelList gates) =
      denoteTwoLevelList (gates.map QubitTwoLevel.toFinTwoLevel) := by
  rw [denoteQubitTwoLevelList, UMat.reindex_chronologicalDenote]
  simp [denoteTwoLevelList, chronologicalDenote, List.map_map,
    Function.comp_def]

end QuantumCircuit
