import QuantumCircuit.Approximation
import QuantumCircuit.Circuit.Semantics

/-!
# Approximation under a single-wire embedding

This module shows that embedding a one-qubit unitary on a target wire preserves
the `L²` operator-norm error, including the global phase used by
`ApproxPhaseEq`.
-/

namespace QuantumCircuit

open scoped Matrix.Norms.L2Operator

namespace ApproximationEmbedding

/-- Simultaneously reindexing the rows and columns of a complex square matrix
is a star-algebra equivalence. -/
private def matrixReindexStarAlgEquiv {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix κ κ ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) fun A => by
    change Matrix.reindex e e (star A) = star (Matrix.reindex e e A)
    simp only [Matrix.star_eq_conjTranspose]
    exact (Matrix.conjTranspose_reindex e e A).symm

/-- Repeating the same square matrix along a block diagonal is a star-algebra
homomorphism. -/
private def constantBlockStarAlgHom (ρ : Type*) [Fintype ρ] [DecidableEq ρ] :
    Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ]
      Matrix (Fin 2 × ρ) (Fin 2 × ρ) ℂ where
  toFun A := Matrix.blockDiagonal fun _ => A
  map_one' := by
    change
      Matrix.blockDiagonal
          (fun _ : ρ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        1
    exact Matrix.blockDiagonal_one
  map_mul' A B := by
    simpa only using
      (Matrix.blockDiagonal_mul
        (fun _ : ρ => A) (fun _ : ρ => B))
  map_zero' := by
    change
      Matrix.blockDiagonal
          (fun _ : ρ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) =
        0
    exact Matrix.blockDiagonal_zero
  map_add' A B := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h : r = s <;>
      simp [Matrix.blockDiagonal_apply, h]
  commutes' z := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h : r = s
    · subst s
      simp [Matrix.blockDiagonal_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.one_apply]
    · simp [Matrix.blockDiagonal_apply, Algebra.algebraMap_eq_smul_one,
        h]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose]

/-- Simultaneous row/column reindexing preserves the `L²` operator norm. -/
private theorem norm_matrix_reindex {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  letI : CStarAlgebra (Matrix ι ι ℂ) :=
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := inferInstance
      toStarModule := inferInstance }
  letI : CStarAlgebra (Matrix κ κ ℂ) :=
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := inferInstance
      toStarModule := inferInstance }
  exact StarAlgEquiv.norm_map (matrixReindexStarAlgEquiv e) A

/-- Repeating a matrix on every block of a nonempty block diagonal preserves
the `L²` operator norm. -/
private theorem norm_constant_blockDiagonal
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.blockDiagonal (fun _ : ρ => A)‖ = ‖A‖ := by
  letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := inferInstance
      toStarModule := inferInstance }
  letI : CStarAlgebra (Matrix (Fin 2 × ρ) (Fin 2 × ρ) ℂ) :=
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := inferInstance
      toStarModule := inferInstance }
  apply NonUnitalStarAlgHom.norm_map (constantBlockStarAlgHom ρ)
  intro A B h
  have hfamily :
      (fun _ : ρ => A) = fun _ : ρ => B :=
    Matrix.blockDiagonal_injective h
  exact congrFun hfamily (Classical.choice ‹Nonempty ρ›)

/-- Embedding a constant one-qubit matrix on a target wire preserves its
`L²` operator norm. -/
theorem norm_targetBlockUnitary_matrix {n : ℕ} (target : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.reindex (basisTargetEquiv target).symm
        (basisTargetEquiv target).symm
        (Matrix.blockDiagonal (fun _ : TargetRest n target => A))‖ =
      ‖A‖ := by
  rw [norm_matrix_reindex]
  exact norm_constant_blockDiagonal A

/-- The target-wire embedding preserves the distance between two constant
one-qubit blocks, after applying the same scalar to the second block. -/
theorem norm_targetBlockUnitary_sub_smul {n : ℕ} (target : Fin n)
    (A B : U2) (z : ℂ) :
    ‖(targetBlockUnitary target (fun _ => A) :
          Matrix (Basis n) (Basis n) ℂ) -
        z • (targetBlockUnitary target (fun _ => B) :
          Matrix (Basis n) (Basis n) ℂ)‖ =
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) -
        z • (B : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  have hmatrix :
      (targetBlockUnitary target (fun _ => A) :
            Matrix (Basis n) (Basis n) ℂ) -
          z • (targetBlockUnitary target (fun _ => B) :
            Matrix (Basis n) (Basis n) ℂ) =
        Matrix.reindex (basisTargetEquiv target).symm
          (basisTargetEquiv target).symm
          (Matrix.blockDiagonal
            (fun _ : TargetRest n target =>
              (A : Matrix (Fin 2) (Fin 2) ℂ) -
                z • (B : Matrix (Fin 2) (Fin 2) ℂ))) := by
    ext x y
    change
      targetBlockUnitary target (fun _ => A) x y -
          z * targetBlockUnitary target (fun _ => B) x y =
        Matrix.blockDiagonal
          (fun _ : TargetRest n target =>
            (A : Matrix (Fin 2) (Fin 2) ℂ) -
              z • (B : Matrix (Fin 2) (Fin 2) ℂ))
          (basisTargetEquiv target x) (basisTargetEquiv target y)
    rw [targetBlockUnitary_apply, targetBlockUnitary_apply]
    rw [Matrix.blockDiagonal_apply]
    by_cases hrest :
        (basisTargetEquiv target x).2 =
          (basisTargetEquiv target y).2
    · simp [hrest, Matrix.sub_apply, Matrix.smul_apply]
    · simp [hrest]
  rw [hmatrix]
  exact norm_targetBlockUnitary_matrix target _

end ApproximationEmbedding

/-- A one-qubit projective approximation keeps the same tolerance when both
unitaries are embedded on an arbitrary target wire. -/
theorem ApproxPhaseEq.targetBlockUnitary {n : ℕ} (target : Fin n)
    {ε : ℝ} {A B : U2} (h : ApproxPhaseEq ε A B) :
    ApproxPhaseEq ε
      (targetBlockUnitary target (fun _ => A))
      (targetBlockUnitary target (fun _ => B)) := by
  rcases h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [ApproximationEmbedding.norm_targetBlockUnitary_sub_smul]
  exact hz

end QuantumCircuit
