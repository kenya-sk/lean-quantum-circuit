import QuantumCircuit.Basic

/-!
# Two-level unitary matrices

A two-level unitary changes exactly two distinguished coordinates.  Internally
we reindex the block matrix `block ⊕ 1` along an explicit equivalence between
those two coordinates plus their complement and `Fin d`.
-/

namespace QuantumCircuit

/-- A unitary acting on two distinct coordinates of `Fin d`.

Index `0` of `block` corresponds to `i`, and index `1` corresponds to `j`.
-/
structure TwoLevel (d : ℕ) where
  /-- Coordinate corresponding to block index `0`. -/
  i : Fin d
  /-- Coordinate corresponding to block index `1`. -/
  j : Fin d
  /-- The two active coordinates are distinct. -/
  hij : i ≠ j
  /-- The active `2 × 2` unitary block. -/
  block : U2

namespace TwoLevel

/-- Coordinates outside the active pair of a two-level unitary. -/
abbrev Complement {d : ℕ} (g : TwoLevel d) :=
  {k : Fin d // ¬ (k = g.i ∨ k = g.j)}

/-- Identify `Fin 2` with the two active coordinates in their declared order. -/
def pairEquiv {d : ℕ} (g : TwoLevel d) :
    Fin 2 ≃ {k : Fin d // k = g.i ∨ k = g.j} where
  toFun a := if a = 0 then ⟨g.i, Or.inl rfl⟩ else ⟨g.j, Or.inr rfl⟩
  invFun k := if k.1 = g.i then 0 else 1
  left_inv a := by
    fin_cases a <;> simp [g.hij.symm]
  right_inv k := by
    rcases k with ⟨k, hk⟩
    apply Subtype.ext
    rcases hk with rfl | rfl
    · simp
    · simp [g.hij.symm]

/-- Decompose `Fin d` into the ordered active pair and its complement. -/
def indexEquiv {d : ℕ} (g : TwoLevel d) :
    Fin 2 ⊕ Complement g ≃ Fin d :=
  (Equiv.sumCongr g.pairEquiv (Equiv.refl (Complement g))).trans
    (Equiv.sumCompl fun k : Fin d => k = g.i ∨ k = g.j)

@[simp]
theorem indexEquiv_apply_zero {d : ℕ} (g : TwoLevel d) :
    g.indexEquiv (Sum.inl 0) = g.i := by
  simp [indexEquiv, pairEquiv]

@[simp]
theorem indexEquiv_apply_one {d : ℕ} (g : TwoLevel d) :
    g.indexEquiv (Sum.inl 1) = g.j := by
  simp [indexEquiv, pairEquiv]

@[simp]
theorem indexEquiv_apply_complement {d : ℕ} (g : TwoLevel d)
    (k : Complement g) : g.indexEquiv (Sum.inr k) = k.1 := by
  simp [indexEquiv]

@[simp]
theorem indexEquiv_symm_i {d : ℕ} (g : TwoLevel d) :
    g.indexEquiv.symm g.i = Sum.inl 0 := by
  apply g.indexEquiv.injective
  simp

@[simp]
theorem indexEquiv_symm_j {d : ℕ} (g : TwoLevel d) :
    g.indexEquiv.symm g.j = Sum.inl 1 := by
  apply g.indexEquiv.injective
  simp

@[simp]
theorem indexEquiv_symm_outside {d : ℕ} (g : TwoLevel d) (k : Fin d)
    (hki : k ≠ g.i) (hkj : k ≠ g.j) :
    g.indexEquiv.symm k = Sum.inr ⟨k, by simp [hki, hkj]⟩ := by
  apply g.indexEquiv.injective
  simp

/-- The block-diagonal unitary before restoring the original coordinate labels. -/
def sumUnitary {d : ℕ} (g : TwoLevel d) : UMat (Fin 2 ⊕ Complement g) :=
  ⟨Matrix.fromBlocks (g.block : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    have hblock :
        (g.block : Matrix (Fin 2) (Fin 2) ℂ) *
            Matrix.conjTranspose (g.block : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.mem_unitaryGroup_iff.mp g.block.2
    simp [hblock]⟩

/-- Embed a two-level unitary into all `d` coordinates. -/
def toUnitary {d : ℕ} (g : TwoLevel d) : UMat (Fin d) :=
  UMat.reindex g.indexEquiv g.sumUnitary

/-- The `(i,i)` entry of an embedded two-level unitary. -/
@[simp]
theorem toUnitary_apply_ii {d : ℕ} (g : TwoLevel d) :
    g.toUnitary g.i g.i = g.block 0 0 := by
  simp [toUnitary, sumUnitary]

/-- The `(i,j)` entry of an embedded two-level unitary. -/
@[simp]
theorem toUnitary_apply_ij {d : ℕ} (g : TwoLevel d) :
    g.toUnitary g.i g.j = g.block 0 1 := by
  simp [toUnitary, sumUnitary]

/-- The `(j,i)` entry of an embedded two-level unitary. -/
@[simp]
theorem toUnitary_apply_ji {d : ℕ} (g : TwoLevel d) :
    g.toUnitary g.j g.i = g.block 1 0 := by
  simp [toUnitary, sumUnitary]

/-- The `(j,j)` entry of an embedded two-level unitary. -/
@[simp]
theorem toUnitary_apply_jj {d : ℕ} (g : TwoLevel d) :
    g.toUnitary g.j g.j = g.block 1 1 := by
  simp [toUnitary, sumUnitary]

/-- Outside the active pair the embedding is the identity, with zero cross terms. -/
theorem toUnitary_apply_outside {d : ℕ} (g : TwoLevel d) (k l : Fin d)
    (hki : k ≠ g.i) (hkj : k ≠ g.j) :
    g.toUnitary k l = if k = l then 1 else 0 := by
  by_cases hli : l = g.i
  · subst l
    simp [toUnitary, sumUnitary, hki, hkj]
  by_cases hlj : l = g.j
  · subst l
    simp [toUnitary, sumUnitary, hki, hkj]
  simp [toUnitary, sumUnitary, hki, hkj, hli, hlj, Matrix.one_apply]

/-- Invert a two-level gate without changing its active-coordinate order. -/
def inv {d : ℕ} (g : TwoLevel d) : TwoLevel d where
  i := g.i
  j := g.j
  hij := g.hij
  block := g.block⁻¹

/-- Embedding commutes with inversion. -/
@[simp]
theorem toUnitary_inv {d : ℕ} (g : TwoLevel d) :
    g.inv.toUnitary = g.toUnitary⁻¹ := by
  unfold toUnitary
  rw [← UMat.reindex_inv]
  congr 1
  apply Matrix.UnitaryGroup.ext
  intro k l
  rcases k with k | k <;> rcases l with l | l
  · simp [sumUnitary, inv, Matrix.star_eq_conjTranspose]
  · simp only [sumUnitary, inv]
    change (0 : ℂ) = star (0 : ℂ)
    simp
  · simp only [sumUnitary, inv]
    change (0 : ℂ) = star (0 : ℂ)
    simp
  · simp only [sumUnitary, inv]
    change (if k = l then 1 else 0 : ℂ) =
      star (if l = k then 1 else 0 : ℂ)
    by_cases h : k = l
    · subst l
      simp
    · have h' : l ≠ k := Ne.symm h
      simp [h, h']

end TwoLevel

/-- Denotation of a time-ordered list of two-level gates. -/
def denoteTwoLevelList {d : ℕ} (gates : List (TwoLevel d)) : UMat (Fin d) :=
  chronologicalDenote TwoLevel.toUnitary gates

/-- The empty two-level list denotes the identity. -/
@[simp]
theorem denoteTwoLevelList_nil {d : ℕ} :
    denoteTwoLevelList ([] : List (TwoLevel d)) = 1 :=
  rfl

/-- Appending two-level lists composes the second denotation on the left. -/
theorem denoteTwoLevelList_append {d : ℕ}
    (first second : List (TwoLevel d)) :
    denoteTwoLevelList (first ++ second) =
      denoteTwoLevelList second * denoteTwoLevelList first :=
  chronologicalDenote_append TwoLevel.toUnitary first second

end QuantumCircuit
