import QuantumCircuit.Matrix.TwoLevel
import QuantumCircuit.Matrix.Givens

/-!
# Factorization into two-level unitaries

This module eliminates the first column of a unitary by chronological Givens
rotations, identifies the remaining tail block as a smaller unitary, and repeats
by dimension induction.  Lists are in execution order: later matrices multiply
on the left.
-/

namespace QuantumCircuit

open scoped Matrix ComplexConjugate

namespace Factorization

/-! ## Entrywise API for embedded two-level gates -/

/-- Complete entrywise description of a two-level unitary. -/
theorem twoLevel_apply {d : ℕ} (g : TwoLevel d) (k l : Fin d) :
    g.toUnitary k l =
      if k = g.i then
        if l = g.i then g.block 0 0 else if l = g.j then g.block 0 1 else 0
      else if k = g.j then
        if l = g.i then g.block 1 0 else if l = g.j then g.block 1 1 else 0
      else if k = l then 1 else 0 := by
  by_cases hki : k = g.i
  · subst k
    simp only [ite_true]
    by_cases hli : l = g.i
    · subst l
      simp
    by_cases hlj : l = g.j
    · subst l
      simp [g.hij.symm]
    simp only [hli, hlj, ite_false]
    simp [TwoLevel.toUnitary, TwoLevel.sumUnitary, hli, hlj]
  by_cases hkj : k = g.j
  · subst k
    simp only [hki, ite_false, ite_true]
    by_cases hli : l = g.i
    · subst l
      simp
    by_cases hlj : l = g.j
    · subst l
      simp [g.hij.symm]
    simp only [hli, hlj, ite_false]
    simp [TwoLevel.toUnitary, TwoLevel.sumUnitary, hli, hlj]
  · rw [g.toUnitary_apply_outside k l hki hkj]
    simp [hki, hkj]

/-! ## First-column Givens elimination -/

/-- Collapse a finite sum supported at two distinct indices. -/
theorem sum_two_indices {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (i j : ι) (hij : i ≠ j) (a b : ι → R) :
    (∑ k, if k = i then a k else if k = j then b k else 0) = a i + b j := by
  calc
    (∑ k, if k = i then a k else if k = j then b k else 0) =
        ∑ k, ((if k = i then a k else 0) + (if k = j then b k else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i
      · subst k
        simp [hij]
      · simp [hki]
    _ = a i + b j := by
      rw [Finset.sum_add_distrib]
      simp

/-- A nonzero coordinate, used as an elimination target. -/
abbrev NonzeroWire (d : ℕ) [NeZero d] := {q : Fin d // q ≠ 0}

/-- The Givens gate which eliminates entry `(q, 0)` of `U`. -/
noncomputable def eliminationGate {d : ℕ} [NeZero d]
    (U : UMat (Fin d)) (q : NonzeroWire d) : TwoLevel d where
  i := 0
  j := q
  hij := q.property.symm
  block := givens (U 0 0) (U q 0)

/-- Applying an elimination gate makes its target entry in column zero vanish. -/
@[simp]
theorem eliminationGate_mul_apply_target {d : ℕ} [NeZero d]
    (U : UMat (Fin d)) (q : NonzeroWire d) :
    ((eliminationGate U q).toUnitary * U) q 0 = 0 := by
  have hpair := givens_mul_pair_second (U 0 0) (U q 0)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hpair
  change
    (((eliminationGate U q).toUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (U : Matrix (Fin d) (Fin d) ℂ)) q 0 = 0
  rw [Matrix.mul_apply]
  simp only [eliminationGate, twoLevel_apply]
  simp only [q.property, if_false, if_true, ite_mul, zero_mul]
  rw [sum_two_indices (0 : Fin d) (q : Fin d) q.property.symm]
  simpa using hpair

/-- The new leading entry is the nonnegative real Givens radius. -/
theorem eliminationGate_mul_apply_zero {d : ℕ} [NeZero d]
    (U : UMat (Fin d)) (q : NonzeroWire d) :
    ((eliminationGate U q).toUnitary * U) 0 0 =
      (givensRadius (U 0 0) (U q 0) : ℂ) := by
  have hpair := givens_mul_pair_first (U 0 0) (U q 0)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hpair
  change
    (((eliminationGate U q).toUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (U : Matrix (Fin d) (Fin d) ℂ)) 0 0 = _
  rw [Matrix.mul_apply]
  simp only [eliminationGate, twoLevel_apply]
  simp only [if_true, ite_mul, zero_mul]
  rw [sum_two_indices (0 : Fin d) (q : Fin d) q.property.symm]
  simpa using hpair

/-- An elimination gate leaves every other nonzero row unchanged. -/
theorem eliminationGate_mul_apply_other {d : ℕ} [NeZero d]
    (U : UMat (Fin d)) (q r : NonzeroWire d) (hrq : r ≠ q) (j : Fin d) :
    ((eliminationGate U q).toUnitary * U) r j = U r j := by
  change
    (((eliminationGate U q).toUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (U : Matrix (Fin d) (Fin d) ℂ)) r j = U r j
  rw [Matrix.mul_apply]
  simp only [eliminationGate, twoLevel_apply]
  have hrq' : (r : Fin d) ≠ q := fun h => hrq (Subtype.ext h)
  simp [r.property, hrq']

/-- Chronological Givens gates eliminating the listed nonzero rows. -/
noncomputable def eliminateRows {d : ℕ} [NeZero d] :
    List (NonzeroWire d) → UMat (Fin d) → List (TwoLevel d)
  | [], _ => []
  | q :: qs, U =>
      let g := eliminationGate U q
      g :: eliminateRows qs (g.toUnitary * U)

/-- Matrix produced after eliminating the listed rows. -/
noncomputable def eliminatedMatrix {d : ℕ} [NeZero d]
    (qs : List (NonzeroWire d)) (U : UMat (Fin d)) : UMat (Fin d) :=
  denoteTwoLevelList (eliminateRows qs U) * U

@[simp]
theorem eliminatedMatrix_nil {d : ℕ} [NeZero d] (U : UMat (Fin d)) :
    eliminatedMatrix [] U = U := by
  simp [eliminatedMatrix, eliminateRows, denoteTwoLevelList]

/-- One elimination step followed by the remaining steps. -/
theorem eliminatedMatrix_cons {d : ℕ} [NeZero d]
    (q : NonzeroWire d) (qs : List (NonzeroWire d)) (U : UMat (Fin d)) :
    eliminatedMatrix (q :: qs) U =
      eliminatedMatrix qs ((eliminationGate U q).toUnitary * U) := by
  unfold eliminatedMatrix
  change
    chronologicalDenote TwoLevel.toUnitary
        (eliminationGate U q ::
          eliminateRows qs ((eliminationGate U q).toUnitary * U)) * U =
      chronologicalDenote TwoLevel.toUnitary
          (eliminateRows qs ((eliminationGate U q).toUnitary * U)) *
        ((eliminationGate U q).toUnitary * U)
  rw [chronologicalDenote_cons, mul_assoc]

/-- A row not listed for elimination is unchanged. -/
theorem eliminatedMatrix_apply_not_mem {d : ℕ} [NeZero d]
    (qs : List (NonzeroWire d)) (U : UMat (Fin d)) (r : NonzeroWire d)
    (hr : r ∉ qs) (j : Fin d) : eliminatedMatrix qs U r j = U r j := by
  induction qs generalizing U with
  | nil => simp
  | cons q qs ih =>
      rw [eliminatedMatrix_cons]
      have hrq : r ≠ q := by
        intro h
        exact hr (h ▸ List.mem_cons_self)
      have hrs : r ∉ qs := fun h => hr (List.mem_cons_of_mem q h)
      rw [ih ((eliminationGate U q).toUnitary * U) hrs]
      exact eliminationGate_mul_apply_other U q r hrq j

/-- Every listed row is zero in the final first column. -/
theorem eliminatedMatrix_apply_zero_of_mem {d : ℕ} [NeZero d]
    (qs : List (NonzeroWire d)) (hqs : qs.Nodup) (U : UMat (Fin d))
    (r : NonzeroWire d) (hr : r ∈ qs) : eliminatedMatrix qs U r 0 = 0 := by
  induction qs generalizing U with
  | nil => simp at hr
  | cons q qs ih =>
      rw [eliminatedMatrix_cons]
      rw [List.nodup_cons] at hqs
      rcases List.mem_cons.mp hr with rfl | hrs
      · rw [eliminatedMatrix_apply_not_mem qs
          ((eliminationGate U r).toUnitary * U) r hqs.1]
        exact eliminationGate_mul_apply_target U r
      · exact ih hqs.2 ((eliminationGate U q).toUnitary * U) hrs

/-- A nonempty elimination pass ends with a nonnegative real leading entry. -/
theorem eliminatedMatrix_zero_nonnegativeReal {d : ℕ} [NeZero d]
    (q : NonzeroWire d) (qs : List (NonzeroWire d)) (U : UMat (Fin d)) :
    ∃ r : ℝ, 0 ≤ r ∧ eliminatedMatrix (q :: qs) U 0 0 = (r : ℂ) := by
  cases qs with
  | nil =>
      refine ⟨givensRadius (U 0 0) (U q 0), givensRadius_nonneg _ _, ?_⟩
      rw [eliminatedMatrix_cons, eliminatedMatrix_nil]
      exact eliminationGate_mul_apply_zero U q
  | cons p ps =>
      rw [eliminatedMatrix_cons]
      exact eliminatedMatrix_zero_nonnegativeReal p ps
        ((eliminationGate U q).toUnitary * U)

/-- All nonzero coordinates of `Fin (n + 2)`, in increasing order. -/
def tailWires (n : ℕ) : List (NonzeroWire (n + 2)) :=
  List.ofFn fun q : Fin (n + 1) => ⟨q.succ, q.succ_ne_zero⟩

/-- The list of tail wires contains no duplicates. -/
theorem tailWires_nodup (n : ℕ) : (tailWires n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.succ_injective (n + 1)
  exact congrArg Subtype.val h

/-- A nonzero wire belongs to the complete tail-wire list. -/
theorem mem_tailWires (n : ℕ) (q : NonzeroWire (n + 2)) : q ∈ tailWires n := by
  rw [tailWires, List.mem_ofFn']
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero q.property
  exact ⟨i, Subtype.ext hi⟩

/-- The Givens list used to eliminate the first column in dimension `n + 2`. -/
noncomputable def eliminateFirstColumn (n : ℕ) (U : UMat (Fin (n + 2))) :
    List (TwoLevel (n + 2)) :=
  eliminateRows (tailWires n) U

/-- The matrix obtained by the first-column elimination pass. -/
noncomputable def firstColumnReduced (n : ℕ) (U : UMat (Fin (n + 2))) :
    UMat (Fin (n + 2)) :=
  eliminatedMatrix (tailWires n) U

/-- The elimination list has the advertised left-multiplication semantics. -/
theorem eliminateFirstColumn_correct (n : ℕ) (U : UMat (Fin (n + 2))) :
    firstColumnReduced n U = denoteTwoLevelList (eliminateFirstColumn n U) * U :=
  rfl

/-- Every nonzero row of the reduced first column is zero. -/
theorem firstColumnReduced_apply_tail (n : ℕ) (U : UMat (Fin (n + 2)))
    (q : NonzeroWire (n + 2)) : firstColumnReduced n U q 0 = 0 :=
  eliminatedMatrix_apply_zero_of_mem (tailWires n) (tailWires_nodup n) U q
    (mem_tailWires n q)

/-- The leading entry after first-column elimination is a nonnegative real. -/
theorem firstColumnReduced_zero_nonnegativeReal (n : ℕ)
    (U : UMat (Fin (n + 2))) :
    ∃ r : ℝ, 0 ≤ r ∧ firstColumnReduced n U 0 0 = (r : ℂ) := by
  have hne : tailWires n ≠ [] := by
    simp [tailWires]
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
  rw [firstColumnReduced, hq]
  exact eliminatedMatrix_zero_nonnegativeReal q qs U

/-! ## Recovering the head block from unitarity -/

/--
A unitary with zero tail in its first column and a nonnegative-real leading
entry has first column equal to the first standard basis vector.
-/
theorem firstColumn_eq_e0_of_eliminated_unitary {d : ℕ} [NeZero d]
    (B : UMat (Fin d))
    (htail : ∀ q : NonzeroWire d, B q 0 = 0)
    (hreal : ∃ r : ℝ, 0 ≤ r ∧ B 0 0 = (r : ℂ)) :
    ∀ i : Fin d, B i 0 = if i = 0 then 1 else 0 := by
  have hunit := Matrix.UnitaryGroup.star_mul_self B
  have h00 := congrArg
    (fun M : Matrix (Fin d) (Fin d) ℂ => M 0 0) hunit
  rw [Matrix.mul_apply] at h00
  simp only [Matrix.star_apply, Matrix.one_apply, if_pos] at h00
  have hdiag : star (B 0 0) * B 0 0 = 1 := by
    calc
      star (B 0 0) * B 0 0 =
          ∑ k : Fin d, star (B k 0) * B k 0 := by
        symm
        apply Finset.sum_eq_single 0
        · intro k _ hk
          rw [htail ⟨k, hk⟩]
          simp
        · simp
      _ = 1 := h00
  obtain ⟨r, hr, hrB⟩ := hreal
  have hrSq : r * r = 1 := by
    rw [hrB] at hdiag
    have hdiag' : (r : ℂ) * (r : ℂ) = 1 := by
      simpa using hdiag
    exact_mod_cast hdiag'
  have hrOne : r = 1 := by nlinarith
  intro i
  by_cases hi : i = 0
  · subst i
    simp [hrB, hrOne]
  · simpa [hi] using htail ⟨i, hi⟩

/-- A unitary whose first column is `e₀` also has first row `e₀ᵀ`. -/
theorem firstRow_eq_e0_of_firstColumn_eq_e0 {d : ℕ} [NeZero d]
    (B : UMat (Fin d))
    (hcol : ∀ i : Fin d, B i 0 = if i = 0 then 1 else 0) :
    ∀ j : Fin d, B 0 j = if j = 0 then 1 else 0 := by
  intro j
  have hunit := Matrix.UnitaryGroup.star_mul_self B
  have h0j := congrArg
    (fun M : Matrix (Fin d) (Fin d) ℂ => M 0 j) hunit
  rw [Matrix.mul_apply] at h0j
  simpa [Matrix.star_apply, Matrix.one_apply, hcol, eq_comm] using h0j

/-- The reduced matrix has first column exactly `e₀`. -/
theorem firstColumnReduced_eq_e0 (n : ℕ) (U : UMat (Fin (n + 2))) :
    ∀ i : Fin (n + 2), firstColumnReduced n U i 0 = if i = 0 then 1 else 0 :=
  firstColumn_eq_e0_of_eliminated_unitary (firstColumnReduced n U)
    (firstColumnReduced_apply_tail n U)
    (firstColumnReduced_zero_nonnegativeReal n U)

/-- The reduced matrix has first row exactly `e₀ᵀ`. -/
theorem firstColumnReduced_firstRow_eq_e0 (n : ℕ) (U : UMat (Fin (n + 2))) :
    ∀ j : Fin (n + 2), firstColumnReduced n U 0 j = if j = 0 then 1 else 0 :=
  firstRow_eq_e0_of_firstColumn_eq_e0 (firstColumnReduced n U)
    (firstColumnReduced_eq_e0 n U)

/-! ## Tail blocks and their embedding -/

/-- The matrix obtained by deleting row and column zero. -/
def tailBlockMatrix {n : ℕ} (B : UMat (Fin (n + 2))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => B i.succ j.succ

/-- The tail block of a unitary with first row `e₀ᵀ` is unitary. -/
theorem tailBlock_unitary {n : ℕ} (B : UMat (Fin (n + 2)))
    (hrow : ∀ j : Fin (n + 2), B 0 j = if j = 0 then 1 else 0) :
    tailBlockMatrix B ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin (n + 1), star (B k.succ i.succ) * B k.succ j.succ) =
    (if i = j then 1 else 0)
  have hunit := Matrix.UnitaryGroup.star_mul_self B
  have hij := congrArg
    (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => M i.succ j.succ) hunit
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
  simpa [Matrix.star_apply, Matrix.one_apply, hrow] using hij

/-- The unitary tail block of a first-column-reduced matrix. -/
noncomputable def tailBlock (n : ℕ) (U : UMat (Fin (n + 2))) :
    UMat (Fin (n + 1)) :=
  ⟨tailBlockMatrix (firstColumnReduced n U),
    tailBlock_unitary (firstColumnReduced n U)
      (firstColumnReduced_firstRow_eq_e0 n U)⟩

/-- Identify a head coordinate and `n` tail coordinates with `Fin (n + 1)`. -/
def headTailEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.one_add n))

@[simp]
theorem headTailEquiv_apply_head (n : ℕ) :
    headTailEquiv n (Sum.inl 0) = 0 := by
  apply Fin.ext
  rfl

@[simp]
theorem headTailEquiv_apply_tail (n : ℕ) (i : Fin n) :
    headTailEquiv n (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [headTailEquiv, finSumFinEquiv_apply_right]

@[simp]
theorem headTailEquiv_symm_zero (n : ℕ) :
    (headTailEquiv n).symm 0 = Sum.inl 0 := by
  apply (headTailEquiv n).injective
  simp

@[simp]
theorem headTailEquiv_symm_succ (n : ℕ) (i : Fin n) :
    (headTailEquiv n).symm i.succ = Sum.inr i := by
  apply (headTailEquiv n).injective
  simp

/-- The block sum `1 ⊕ V` before reindexing to `Fin (n + 1)`. -/
def headTailSumUnitary {n : ℕ} (V : UMat (Fin n)) :
    UMat (Fin 1 ⊕ Fin n) :=
  ⟨Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      (V : Matrix (Fin n) (Fin n) ℂ), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    have hV :
        (V : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.conjTranspose (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.property
    simp [hV]⟩

/-- Embed a tail unitary as `1 ⊕ V`. -/
def tailEmbed {n : ℕ} (V : UMat (Fin n)) : UMat (Fin (n + 1)) :=
  UMat.reindex (headTailEquiv n) (headTailSumUnitary V)

@[simp]
theorem tailEmbed_apply_zero_zero {n : ℕ} (V : UMat (Fin n)) :
    tailEmbed V 0 0 = 1 := by
  simp [tailEmbed, headTailSumUnitary]

@[simp]
theorem tailEmbed_apply_zero_succ {n : ℕ} (V : UMat (Fin n)) (j : Fin n) :
    tailEmbed V 0 j.succ = 0 := by
  simp [tailEmbed, headTailSumUnitary]

@[simp]
theorem tailEmbed_apply_succ_zero {n : ℕ} (V : UMat (Fin n)) (i : Fin n) :
    tailEmbed V i.succ 0 = 0 := by
  simp [tailEmbed, headTailSumUnitary]

@[simp]
theorem tailEmbed_apply_succ_succ {n : ℕ} (V : UMat (Fin n)) (i j : Fin n) :
    tailEmbed V i.succ j.succ = V i j := by
  simp [tailEmbed, headTailSumUnitary]

/-- Tail embedding preserves multiplication. -/
theorem tailEmbed_mul {n : ℕ} (V W : UMat (Fin n)) :
    tailEmbed (V * W) = tailEmbed V * tailEmbed W := by
  unfold tailEmbed
  rw [← UMat.reindex_mul]
  congr 1
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      ((V : Matrix (Fin n) (Fin n) ℂ) *
        (W : Matrix (Fin n) (Fin n) ℂ)) =
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (V : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (W : Matrix (Fin n) (Fin n) ℂ)
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Tail embedding preserves the identity. -/
@[simp]
theorem tailEmbed_one (n : ℕ) : tailEmbed (1 : UMat (Fin n)) = 1 := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · simp
  · simp [eq_comm]
  · simp
  · simp [Matrix.one_apply]

/-- Lift a two-level gate from the tail into one additional head coordinate. -/
def liftTailTwoLevel {n : ℕ} (g : TwoLevel n) : TwoLevel (n + 1) where
  i := g.i.succ
  j := g.j.succ
  hij := fun h => g.hij (Fin.succ_injective n h)
  block := g.block

/-- Lifting a tail gate agrees with block-diagonal embedding. -/
theorem liftTailTwoLevel_correct {n : ℕ} (g : TwoLevel n) :
    (liftTailTwoLevel g).toUnitary = tailEmbed g.toUnitary := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · simp [twoLevel_apply, liftTailTwoLevel, eq_comm]
  · simp [twoLevel_apply, liftTailTwoLevel, eq_comm]
  · simp [twoLevel_apply, liftTailTwoLevel, eq_comm]
  · rw [tailEmbed_apply_succ_succ]
    simp only [twoLevel_apply, liftTailTwoLevel, Fin.succ_inj]

/-- Lifting every gate in a chronological list embeds its denotation. -/
theorem denote_map_liftTailTwoLevel {n : ℕ} (gates : List (TwoLevel n)) :
    denoteTwoLevelList (gates.map liftTailTwoLevel) =
      tailEmbed (denoteTwoLevelList gates) := by
  induction gates with
  | nil => simp [denoteTwoLevelList]
  | cons g gates ih =>
      change chronologicalDenote TwoLevel.toUnitary
        (gates.map liftTailTwoLevel) =
          tailEmbed (chronologicalDenote TwoLevel.toUnitary gates) at ih
      simp only [List.map_cons, denoteTwoLevelList, chronologicalDenote_cons]
      rw [ih, liftTailTwoLevel_correct, ← tailEmbed_mul]

/-- The tail block re-embeds to the full reduced matrix. -/
theorem tailEmbed_tailBlock (n : ℕ) (U : UMat (Fin (n + 2))) :
    tailEmbed (tailBlock n U) = firstColumnReduced n U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · rw [tailEmbed_apply_zero_zero, firstColumnReduced_eq_e0 n U 0]
    simp
  · rw [tailEmbed_apply_zero_succ,
      firstColumnReduced_firstRow_eq_e0 n U j.succ]
    simp
  · rw [tailEmbed_apply_succ_zero, firstColumnReduced_eq_e0 n U i.succ]
    simp
  · simp [tailBlock, tailBlockMatrix]

/-! ## Inverse circuits and dimension induction -/

/-- Reverse a chronological circuit and invert every gate. -/
def inverseTwoLevelCircuit {d : ℕ} (gates : List (TwoLevel d)) :
    List (TwoLevel d) :=
  gates.reverse.map TwoLevel.inv

/-- The reversed gatewise inverse denotes the inverse chronological product. -/
theorem denote_inverseTwoLevelCircuit {d : ℕ} (gates : List (TwoLevel d)) :
    denoteTwoLevelList (inverseTwoLevelCircuit gates) =
      (denoteTwoLevelList gates)⁻¹ := by
  induction gates with
  | nil => simp [inverseTwoLevelCircuit, denoteTwoLevelList]
  | cons g gates ih =>
      change chronologicalDenote TwoLevel.toUnitary
          (gates.reverse.map TwoLevel.inv) =
        (chronologicalDenote TwoLevel.toUnitary gates)⁻¹ at ih
      rw [inverseTwoLevelCircuit, List.reverse_cons, List.map_append,
        denoteTwoLevelList_append]
      simp only [List.map_singleton, denoteTwoLevelList, chronologicalDenote_cons,
        chronologicalDenote_nil, one_mul, TwoLevel.toUnitary_inv]
      rw [ih]
      simp

/-- In dimension two, one two-level gate can carry the entire unitary block. -/
def twoLevelFinTwo (U : U2) : TwoLevel 2 where
  i := 0
  j := 1
  hij := by decide
  block := U

/-- Embedding the full two-dimensional block recovers the original unitary. -/
theorem twoLevelFinTwo_correct (U : U2) :
    (twoLevelFinTwo U).toUnitary = U := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twoLevel_apply, twoLevelFinTwo]

/-- Recursive factorization in dimensions written canonically as `n + 2`. -/
noncomputable def factorTwoLevelAux :
    (n : ℕ) → UMat (Fin (n + 2)) → List (TwoLevel (n + 2))
  | 0, U => [twoLevelFinTwo U]
  | n + 1, U =>
      (factorTwoLevelAux n (tailBlock (n + 1) U)).map liftTailTwoLevel ++
        inverseTwoLevelCircuit (eliminateFirstColumn (n + 1) U)

/-- Correctness of the dimension-indexed recursive factorization. -/
theorem factorTwoLevelAux_correct (n : ℕ) (U : UMat (Fin (n + 2))) :
    denoteTwoLevelList (factorTwoLevelAux n U) = U := by
  induction n with
  | zero =>
      simp only [factorTwoLevelAux, denoteTwoLevelList, chronologicalDenote_cons,
        chronologicalDenote_nil, one_mul]
      exact twoLevelFinTwo_correct U
  | succ n ih =>
      rw [factorTwoLevelAux, denoteTwoLevelList_append,
        denote_inverseTwoLevelCircuit, denote_map_liftTailTwoLevel,
        ih, tailEmbed_tailBlock, eliminateFirstColumn_correct]
      simp

end Factorization

open Factorization

/--
Factor a finite-dimensional unitary into a chronological list of two-level
unitaries.  The hypothesis excludes the dimensions in which no active pair
exists.
-/
noncomputable def factorTwoLevel {d : ℕ} (hd : 2 ≤ d) (U : UMat (Fin d)) :
    List (TwoLevel d) :=
  match d with
  | 0 => False.elim (by omega)
  | 1 => False.elim (by omega)
  | n + 2 => factorTwoLevelAux n U

/-- The chronological denotation of `factorTwoLevel` is the input unitary. -/
theorem factorTwoLevel_correct {d : ℕ} (hd : 2 ≤ d) (U : UMat (Fin d)) :
    denoteTwoLevelList (factorTwoLevel hd U) = U := by
  match d with
  | 0 => omega
  | 1 => omega
  | n + 2 => exact factorTwoLevelAux_correct n U

end QuantumCircuit
