import QuantumCircuit.Basic

/-!
# Square roots of two-dimensional unitaries

Every complex number has an algebraically chosen square root.  Although this
choice need not be continuous on all of `ℂ`, it is continuous on the finite
spectrum of a `2 × 2` matrix.  Applying the continuous functional calculus to
that restricted choice produces a square root of a unitary matrix.  Its spectral
values remain on the unit circle, so the resulting matrix is unitary as well.
-/

namespace QuantumCircuit

open scoped ComplexConjugate ComplexOrder

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace UnitarySqrt

/-- An algebraically chosen square root of a complex number. -/
private noncomputable def complexRoot (z : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)

/-- The chosen complex root squares to its input. -/
private theorem complexRoot_sq (z : ℂ) : complexRoot z ^ 2 = z :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)

/-- A chosen square root of a unit complex number is again unitary. -/
private theorem complexRoot_mem_unitary {z : ℂ} (hz : z ∈ unitary ℂ) :
    complexRoot z ∈ unitary ℂ := by
  have hzNormSq : Complex.normSq z = 1 := by
    have hz' := hz.1
    change conj z * z = 1 at hz'
    rw [← Complex.normSq_eq_conj_mul_self] at hz'
    exact_mod_cast hz'
  have hrootNormSqSq : Complex.normSq (complexRoot z) ^ 2 = Complex.normSq z := by
    have h := congrArg Complex.normSq (complexRoot_sq z)
    simpa only [map_pow] using h
  have hrootNormSq : Complex.normSq (complexRoot z) = 1 := by
    nlinarith [Complex.normSq_nonneg (complexRoot z)]
  rw [Unitary.mem_iff]
  constructor
  · change conj (complexRoot z) * complexRoot z = 1
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hrootNormSq
  · change complexRoot z * conj (complexRoot z) = 1
    rw [mul_comm]
    change conj (complexRoot z) * complexRoot z = 1
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hrootNormSq

/-- The C⋆-algebra used to run the continuous functional calculus on `U2`. -/
private abbrev CStarU2 := CStarMatrix (Fin 2) (Fin 2) ℂ

/-- Regard a `U2` matrix as an element of the matrix C⋆-algebra. -/
private def toCStarU2 (U : U2) : CStarU2 :=
  CStarMatrix.ofMatrix (U : Matrix (Fin 2) (Fin 2) ℂ)

/-- Converting a `U2` matrix to `CStarU2` preserves unitarity. -/
private theorem toCStarU2_mem_unitary (U : U2) :
    toCStarU2 U ∈ unitary CStarU2 := by
  change (U : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.unitaryGroup (Fin 2) ℂ
  exact U.property

/-- The spectrum of a two-dimensional C⋆-matrix is finite. -/
private theorem cstarU2_spectrum_finite (A : CStarU2) :
    (spectrum ℂ A).Finite := by
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarU2 :=
    CStarMatrix.ofMatrixStarAlgEquiv
  rw [← e.apply_symm_apply A, AlgEquiv.spectrum_eq e]
  exact Matrix.finite_spectrum (e.symm A)

/-- The C⋆-matrix obtained by applying the chosen root on the spectrum. -/
private noncomputable def cstarUnitarySqrt (U : U2) : CStarU2 :=
  cfc complexRoot (toCStarU2 U)

/-- The C⋆-functional-calculus square root remains unitary. -/
private theorem cstarUnitarySqrt_mem_unitary (U : U2) :
    cstarUnitarySqrt U ∈ unitary CStarU2 := by
  let A := toCStarU2 U
  have hA : A ∈ unitary CStarU2 := toCStarU2_mem_unitary U
  have hnormal : IsStarNormal A := isStarNormal_of_mem_unitary hA
  have hfinite : (spectrum ℂ A).Finite := cstarU2_spectrum_finite A
  have hcontinuous : ContinuousOn complexRoot (spectrum ℂ A) :=
    hfinite.continuousOn complexRoot
  apply (cfc_unitary_iff complexRoot A hnormal hcontinuous).2
  intro z hz
  exact (complexRoot_mem_unitary
    (spectrum_subset_unitary_of_mem_unitary hA hz)).1

/-- Squaring the C⋆-functional-calculus root recovers the original matrix. -/
private theorem cstarUnitarySqrt_sq (U : U2) :
    cstarUnitarySqrt U * cstarUnitarySqrt U = toCStarU2 U := by
  let A := toCStarU2 U
  have hA : A ∈ unitary CStarU2 := toCStarU2_mem_unitary U
  have hnormal : IsStarNormal A := isStarNormal_of_mem_unitary hA
  have hfinite : (spectrum ℂ A).Finite := cstarU2_spectrum_finite A
  have hcontinuous : ContinuousOn complexRoot (spectrum ℂ A) :=
    hfinite.continuousOn complexRoot
  change cfc complexRoot A * cfc complexRoot A = A
  calc
    cfc complexRoot A * cfc complexRoot A = cfc complexRoot A ^ 2 :=
      (pow_two _).symm
    _ = cfc (fun z ↦ complexRoot z ^ 2) A :=
      (cfc_pow complexRoot 2 A hcontinuous hnormal).symm
    _ = cfc (fun z : ℂ ↦ z) A := by
      apply cfc_congr
      intro z _
      exact complexRoot_sq z
    _ = A := cfc_id' ℂ A hnormal

end UnitarySqrt

/--
A unitary square root of a two-dimensional unitary matrix.

The choice is noncomputable: it selects square roots independently on the finite
spectrum and then uses the continuous functional calculus.
-/
noncomputable def unitarySqrt (U : U2) : U2 :=
  ⟨UnitarySqrt.cstarUnitarySqrt U, UnitarySqrt.cstarUnitarySqrt_mem_unitary U⟩

/-- The selected unitary square root squares exactly to the original unitary. -/
theorem unitarySqrt_sq (U : U2) :
    unitarySqrt U * unitarySqrt U = U := by
  apply Subtype.ext
  exact UnitarySqrt.cstarUnitarySqrt_sq U

end QuantumCircuit
