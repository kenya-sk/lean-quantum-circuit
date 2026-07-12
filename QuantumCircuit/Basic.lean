import Mathlib

/-!
# Basic types and chronological products

This module fixes the index and multiplication conventions used by the
unitary-synthesis development.  States are column vectors, so a gate executed
later occurs on the left of the matrix product.
-/

namespace QuantumCircuit

/-- Unitary matrices over `ℂ` indexed by the finite type `ι`. -/
abbrev UMat (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Matrix.unitaryGroup ι ℂ

/-- The group of single-qubit unitary matrices. -/
abbrev U2 := UMat (Fin 2)

/-- Computational basis states of an `n`-qubit register.

The bit on wire `q : Fin n` in a state `x : Basis n` is `x q`.
-/
abbrev Basis (n : ℕ) := Fin n → Bool

/-- The fixed computational-bit equivalence, with `false ↦ 0` and `true ↦ 1`. -/
def boolFinEquiv : Bool ≃ Fin 2 :=
  finTwoEquiv.symm

/-- The computational-bit encoding of `false` is `0`. -/
@[simp]
theorem boolFinEquiv_false : boolFinEquiv false = 0 :=
  rfl

/-- The computational-bit encoding of `true` is `1`. -/
@[simp]
theorem boolFinEquiv_true : boolFinEquiv true = 1 :=
  rfl

/-- The inverse computational-bit encoding sends `0` to `false`. -/
@[simp]
theorem boolFinEquiv_symm_zero : boolFinEquiv.symm 0 = false :=
  rfl

/-- The inverse computational-bit encoding sends `1` to `true`. -/
@[simp]
theorem boolFinEquiv_symm_one : boolFinEquiv.symm 1 = true :=
  rfl

/-- Multiply a list in chronological order.

The head is executed first.  Consequently `[g₁, g₂, ..., gₘ]` denotes
`gₘ * ... * g₂ * g₁`.
-/
def chronologicalProduct {M : Type*} [Monoid M] : List M → M
  | [] => 1
  | g :: gs => chronologicalProduct gs * g

/-- The chronological product of the empty list is the identity. -/
@[simp]
theorem chronologicalProduct_nil {M : Type*} [Monoid M] :
    chronologicalProduct ([] : List M) = 1 :=
  rfl

/-- A chronological product places the first element on the right. -/
@[simp]
theorem chronologicalProduct_cons {M : Type*} [Monoid M] (g : M) (gs : List M) :
    chronologicalProduct (g :: gs) = chronologicalProduct gs * g :=
  rfl

/-- Appending chronological lists composes the second list on the left. -/
theorem chronologicalProduct_append {M : Type*} [Monoid M] (xs ys : List M) :
    chronologicalProduct (xs ++ ys) = chronologicalProduct ys * chronologicalProduct xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

/-- Denote a gate list using chronological matrix/function composition order. -/
def chronologicalDenote {G M : Type*} [Monoid M] (denote : G → M) (circuit : List G) : M :=
  chronologicalProduct (circuit.map denote)

/-- The empty chronological gate list denotes the identity. -/
@[simp]
theorem chronologicalDenote_nil {G M : Type*} [Monoid M] (denote : G → M) :
    chronologicalDenote denote [] = 1 :=
  rfl

/-- The first gate in a chronological list occurs on the right. -/
@[simp]
theorem chronologicalDenote_cons {G M : Type*} [Monoid M]
    (denote : G → M) (g : G) (circuit : List G) :
    chronologicalDenote denote (g :: circuit) = chronologicalDenote denote circuit * denote g :=
  rfl

/-- Appending gate lists composes their chronological denotations in reverse list order. -/
theorem chronologicalDenote_append {G M : Type*} [Monoid M]
    (denote : G → M) (c₁ c₂ : List G) :
    chronologicalDenote denote (c₁ ++ c₂) =
      chronologicalDenote denote c₂ * chronologicalDenote denote c₁ := by
  simp only [chronologicalDenote, List.map_append, chronologicalProduct_append]

/-- The chronological product specialized to lists of unitary matrices. -/
def denoteUMatList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (matrices : List (UMat ι)) : UMat ι :=
  chronologicalProduct matrices

/-- The empty list of unitary matrices denotes the identity. -/
@[simp]
theorem denoteUMatList_nil {ι : Type*} [Fintype ι] [DecidableEq ι] :
    denoteUMatList ([] : List (UMat ι)) = 1 :=
  rfl

/-- Appending unitary-matrix lists composes the second denotation on the left. -/
theorem denoteUMatList_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : List (UMat ι)) :
    denoteUMatList (c₁ ++ c₂) = denoteUMatList c₂ * denoteUMatList c₁ :=
  chronologicalProduct_append c₁ c₂

namespace UMat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reindex a unitary matrix along an equivalence of basis-index types. -/
def reindex (e : ι ≃ κ) (U : UMat ι) : UMat κ :=
  ⟨Matrix.reindexAlgEquiv ℂ ℂ e (U : Matrix ι ι ℂ), by
    apply Matrix.mem_unitaryGroup_iff'.2
    let f := Matrix.reindexAlgEquiv ℂ ℂ e
    have hstar :
        star (f (U : Matrix ι ι ℂ)) = f (star (U : Matrix ι ι ℂ)) := by
      change (Matrix.reindex e e (U : Matrix ι ι ℂ)).conjTranspose =
        Matrix.reindex e e (U : Matrix ι ι ℂ).conjTranspose
      exact Matrix.conjTranspose_reindex e e (U : Matrix ι ι ℂ)
    calc
      star (f (U : Matrix ι ι ℂ)) * f (U : Matrix ι ι ℂ) =
          f (star (U : Matrix ι ι ℂ)) * f (U : Matrix ι ι ℂ) := by rw [hstar]
      _ = f (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) := by
        rw [map_mul]
      _ = f 1 := by rw [Matrix.UnitaryGroup.star_mul_self U]
      _ = 1 := map_one f⟩

/-- The matrix underlying `UMat.reindex` is `Matrix.reindex` on both indices. -/
@[simp]
theorem coe_reindex (e : ι ≃ κ) (U : UMat ι) :
    (reindex e U : Matrix κ κ ℂ) = Matrix.reindex e e (U : Matrix ι ι ℂ) :=
  rfl

/-- Entrywise description of reindexing a unitary matrix. -/
@[simp]
theorem reindex_apply (e : ι ≃ κ) (U : UMat ι) (i j : κ) :
    reindex e U i j = U (e.symm i) (e.symm j) :=
  rfl

/-- Reindexing preserves the identity unitary. -/
@[simp]
theorem reindex_one (e : ι ≃ κ) :
    reindex e (1 : UMat ι) = 1 := by
  apply Subtype.ext
  exact map_one (Matrix.reindexAlgEquiv ℂ ℂ e)

/-- Reindexing preserves multiplication of unitary matrices. -/
@[simp]
theorem reindex_mul (e : ι ≃ κ) (U V : UMat ι) :
    reindex e (U * V) = reindex e U * reindex e V := by
  apply Subtype.ext
  exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ e)
    (U : Matrix ι ι ℂ) (V : Matrix ι ι ℂ)

/-- Reindexing preserves inverses of unitary matrices. -/
@[simp]
theorem reindex_inv (e : ι ≃ κ) (U : UMat ι) :
    reindex e U⁻¹ = (reindex e U)⁻¹ := by
  apply Subtype.ext
  change Matrix.reindex e e (star (U : Matrix ι ι ℂ)) =
    star (Matrix.reindex e e (U : Matrix ι ι ℂ))
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.conjTranspose_reindex e e (U : Matrix ι ι ℂ)).symm

/-- Reindexing along the identity equivalence changes nothing. -/
@[simp]
theorem reindex_refl (U : UMat ι) :
    reindex (Equiv.refl ι) U = U := by
  apply Subtype.ext
  exact Matrix.reindex_refl_refl (U : Matrix ι ι ℂ)

end UMat

end QuantumCircuit
