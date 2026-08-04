import QuantumCircuit.Approximation
import QuantumCircuit.Circuit.CliffordT
import QuantumCircuit.Circuit.CliffordTDensityAlgebra
import QuantumCircuit.Circuit.EulerZYZ
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Single-qubit Clifford+T density

This module supplies the one-qubit `H`/`T` word language used by the
approximate compiler and develops the topological ingredients of the
projective density proof.

Words are chronological: the head acts first and is therefore the rightmost
factor of the denoting matrix.
-/

namespace QuantumCircuit

open Set Topology
open scoped Matrix

/-! ## One-qubit `H`/`T` words -/

/-- A primitive in a one-qubit word over `H` and `T`. -/
inductive HTGate where
  | h
  | t
  deriving DecidableEq

/-- A chronological one-qubit word over `H` and `T`. -/
abbrev HTWord := List HTGate

/-- Matrix denotation of a one-qubit `H`/`T` primitive. -/
noncomputable def denoteHTGate : HTGate → U2
  | .h => hadamard
  | .t => tGate

/-- Matrix denotation of a chronological one-qubit `H`/`T` word. -/
noncomputable def denoteHTWord (word : HTWord) : U2 :=
  chronologicalDenote denoteHTGate word

/-- The empty `H`/`T` word denotes the identity. -/
@[simp]
theorem denoteHTWord_nil : denoteHTWord [] = 1 :=
  rfl

/-- The first primitive in a chronological word is the rightmost factor. -/
@[simp]
theorem denoteHTWord_cons (gate : HTGate) (word : HTWord) :
    denoteHTWord (gate :: word) = denoteHTWord word * denoteHTGate gate :=
  rfl

/-- Appending words places the later word on the left. -/
theorem denoteHTWord_append (first second : HTWord) :
    denoteHTWord (first ++ second) =
      denoteHTWord second * denoteHTWord first :=
  chronologicalDenote_append denoteHTGate first second

/-- A forward-only word denoting the inverse of one primitive. -/
def inverseHTGate : HTGate → HTWord
  | .h => [.h]
  | .t => [.t, .t, .t, .t, .t, .t, .t]

/-- The inverse of a word, still using forward `H` and `T` primitives only. -/
def inverseHTWord : HTWord → HTWord
  | [] => []
  | gate :: word => inverseHTWord word ++ inverseHTGate gate

@[simp]
theorem denote_inverseHTGate (gate : HTGate) :
    denoteHTWord (inverseHTGate gate) = (denoteHTGate gate)⁻¹ := by
  cases gate
  · simp [inverseHTGate, denoteHTGate]
  · change tGate ^ 7 = tGate⁻¹
    exact tGate_inv.symm

@[simp]
theorem denote_inverseHTWord (word : HTWord) :
    denoteHTWord (inverseHTWord word) = (denoteHTWord word)⁻¹ := by
  induction word with
  | nil => simp [inverseHTWord]
  | cons gate word ih =>
      rw [inverseHTWord, denoteHTWord_append, denote_inverseHTGate, ih,
        denoteHTWord_cons, mul_inv_rev]

namespace HTWord

/-- Place every primitive of a one-qubit word on the selected wire. -/
def onWire {n : ℕ} (word : HTWord) (target : Fin n) :
    CliffordTCircuit n :=
  word.map fun
    | .h => .h target
    | .t => .t target

@[simp]
theorem onWire_nil {n : ℕ} (target : Fin n) :
    onWire [] target = [] :=
  rfl

@[simp]
theorem onWire_cons_h {n : ℕ} (word : HTWord) (target : Fin n) :
    onWire (.h :: word) target = .h target :: onWire word target :=
  rfl

@[simp]
theorem onWire_cons_t {n : ℕ} (word : HTWord) (target : Fin n) :
    onWire (.t :: word) target = .t target :: onWire word target :=
  rfl

@[simp]
theorem onWire_append {n : ℕ} (first second : HTWord) (target : Fin n) :
    onWire (first ++ second) target =
      onWire first target ++ onWire second target := by
  simp [onWire]

end HTWord

/-! ## The projectively saturated `H`/`T` subgroup -/

/-- Taking inverses preserves equality up to global phase. -/
theorem PhaseEq.inv {A B : U2} (h : PhaseEq A B) :
    PhaseEq A⁻¹ B⁻¹ := by
  rcases h with ⟨z, hz⟩
  refine ⟨z⁻¹, ?_⟩
  change
    star (A : Matrix (Fin 2) (Fin 2) ℂ) =
      ((z⁻¹ : Circle) : ℂ) •
        star (B : Matrix (Fin 2) (Fin 2) ℂ)
  rw [hz, star_smul]
  simp only [Complex.star_def, Circle.coe_inv_eq_conj]

/-- The subgroup of one-qubit unitaries represented projectively by finite
`H`/`T` words.  Including arbitrary global phases here exactly matches the
compiler's `ApproxPhaseEq` specification. -/
def projectiveHTSubgroup : Subgroup U2 where
  carrier := {U | ∃ word : HTWord, PhaseEq U (denoteHTWord word)}
  one_mem' := ⟨[], PhaseEq.refl 1⟩
  mul_mem' := by
    rintro A B ⟨first, hfirst⟩ ⟨second, hsecond⟩
    refine ⟨second ++ first, ?_⟩
    rw [denoteHTWord_append]
    exact PhaseEq.mul hfirst hsecond
  inv_mem' := by
    rintro U ⟨word, hword⟩
    refine ⟨inverseHTWord word, ?_⟩
    rw [denote_inverseHTWord]
    exact hword.inv

/-- Every exact `H`/`T` word belongs to the projectively saturated subgroup. -/
theorem denoteHTWord_mem_projectiveHTSubgroup (word : HTWord) :
    denoteHTWord word ∈ projectiveHTSubgroup :=
  ⟨word, PhaseEq.refl _⟩

/-- Every global phase belongs to the projectively saturated subgroup. -/
theorem globalPhase_mem_projectiveHTSubgroup (z : Circle) :
    circleToUnitary z • (1 : U2) ∈ projectiveHTSubgroup := by
  refine ⟨[], ⟨z, ?_⟩⟩
  change
    ((z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rfl

/-- The closed subgroup generated topologically by projective `H`/`T`
words. -/
noncomputable def projectiveHTClosure : Subgroup U2 :=
  projectiveHTSubgroup.topologicalClosure

/-- The exact projective subgroup is contained in its topological closure. -/
theorem projectiveHTSubgroup_le_closure :
    projectiveHTSubgroup ≤ projectiveHTClosure :=
  Subgroup.le_topologicalClosure _

/-- The projective `H`/`T` closure is closed. -/
theorem isClosed_projectiveHTClosure :
    IsClosed (projectiveHTClosure : Set U2) :=
  Subgroup.isClosed_topologicalClosure _

/-! ## Exact subgroup witnesses used by the density argument -/

/-- The chronological `H`/`T` word whose projective normalization has
half-trace `1/4`. -/
noncomputable def hardHTWord : HTWord :=
  [.t, .h, .t, .h, .t, .h, .t, .h, .t, .h,
   .t, .t, .t, .t, .t]

/-- The hard word has the matrix denotation checked in the algebra module. -/
theorem denote_hardHTWord :
    denoteHTWord hardHTWord = hardUnitary := by
  change
    chronologicalProduct (hardHTWord.map denoteHTGate) =
      hardUnitary
  rw [show hardHTWord.map denoteHTGate = hardGeneratorSequence by rfl]
  exact chronologicalProduct_hardGeneratorSequence

/-- The determinant-one hard rotation is represented by the hard word up to
its explicitly checked global phase. -/
theorem hardV_mem_projectiveHTSubgroup :
    hardV ∈ projectiveHTSubgroup := by
  refine ⟨hardHTWord, ⟨hardPhase, ?_⟩⟩
  rw [denote_hardHTWord]
  rfl

theorem hardV_mem_projectiveHTClosure :
    hardV ∈ projectiveHTClosure :=
  projectiveHTSubgroup_le_closure hardV_mem_projectiveHTSubgroup

/-- A chronological Clifford word for a positive quarter-turn about the
`x` axis, up to global phase. -/
noncomputable def quarterTurnHTWord : HTWord :=
  [.h, .t, .t, .h]

theorem denote_quarterTurnHTWord :
    denoteHTWord quarterTurnHTWord =
      hadamard * sGate * hadamard := by
  simp [quarterTurnHTWord, denoteHTWord, chronologicalDenote,
    chronologicalProduct, denoteHTGate, ← tGate_pow_two, pow_two,
    mul_assoc]

/-- The Clifford quarter-turn used to move the dense `z` axis to a
transverse axis is already in the exact projective subgroup. -/
theorem rx_pi_div_two_mem_projectiveHTSubgroup :
    rx (Real.pi / 2) ∈ projectiveHTSubgroup := by
  refine ⟨quarterTurnHTWord, ?_⟩
  rw [denote_quarterTurnHTWord]
  exact phaseEq_rx_pi_div_two_hsh

theorem rx_pi_div_two_mem_projectiveHTClosure :
    rx (Real.pi / 2) ∈ projectiveHTClosure :=
  projectiveHTSubgroup_le_closure
    rx_pi_div_two_mem_projectiveHTSubgroup

/-! ## Irrational rotations and closed subgroups -/

/-- The half-angle selected by the explicit hard `H`/`T` word is an
irrational fraction of one full turn.

The proof is a direct application of Niven's theorem: `1/4` is rational but
is not one of the five rational cosine values possible at rational multiples
of `π`.
-/
theorem irrational_arccos_quarter_div_two_pi :
    Irrational (Real.arccos (1 / 4 : ℝ) / (2 * Real.pi)) := by
  intro hrat
  rcases hrat with ⟨q, hq⟩
  have hangle :
      Real.arccos (1 / 4 : ℝ) = ((2 * q : ℚ) : ℝ) * Real.pi := by
    push_cast at hq ⊢
    field_simp at hq
    nlinarith
  have hcos :
      Real.cos (Real.arccos (1 / 4 : ℝ)) = (1 / 4 : ℝ) :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hniven := niven
    (θ := Real.arccos (1 / 4 : ℝ))
    ⟨2 * q, hangle⟩
    ⟨(1 / 4 : ℚ), by simpa using hcos⟩
  rw [hcos] at hniven
  norm_num at hniven

/-- A closed subgroup that contains the integer orbit of an irrational
circle point contains the whole image of every continuous parametrization
whose orbit is that sequence. -/
theorem closedSubgroup_contains_circle_of_irrational_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p a : ℝ} (K : Subgroup G) (hK : IsClosed (K : Set G))
    (f : AddCircle p → G) (hf : Continuous f)
    (horbit : ∀ z : ℤ, f (z • (a : AddCircle p)) ∈ K)
    (ha : Irrational (a / p)) :
    ∀ x, f x ∈ K := by
  have hd : DenseRange (fun z : ℤ => z • (a : AddCircle p)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  intro x
  refine Dense.induction
    (s := Set.range (fun z : ℤ => z • (a : AddCircle p)))
    hd ?_ ?_ x
  · rintro _ ⟨z, rfl⟩
    exact horbit z
  · exact hK.preimage hf

/-! ## Continuous rotation circles -/

/-- The determinant-one diagonal unitary associated to a point of `Circle`.
For `z = exp(iθ)` this is `Rz (2θ)`. -/
noncomputable def circleRz (z : Circle) : U2 :=
  ⟨Matrix.diagonal ![((z⁻¹ : Circle) : ℂ), (z : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_one]
    funext i
    fin_cases i
    · change
        star (((z⁻¹ : Circle) : ℂ)) * ((z⁻¹ : Circle) : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero (z⁻¹))]
    · change star (z : ℂ) * (z : ℂ) = 1
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero z)]⟩

@[simp]
theorem circleRz_one : circleRz 1 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleRz]

theorem circleRz_mul (z w : Circle) :
    circleRz (z * w) = circleRz z * circleRz w := by
  apply Subtype.ext
  change
    Matrix.diagonal
        ![((((z * w)⁻¹ : Circle) : ℂ)), (((z * w : Circle) : ℂ))] =
      Matrix.diagonal ![((z⁻¹ : Circle) : ℂ), (z : ℂ)] *
        Matrix.diagonal ![((w⁻¹ : Circle) : ℂ), (w : ℂ)]
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

/-- `circleRz` bundled as a multiplicative homomorphism. -/
noncomputable def circleRzHom : Circle →* U2 where
  toFun := circleRz
  map_one' := circleRz_one
  map_mul' := circleRz_mul

@[simp]
theorem circleRzHom_apply (z : Circle) :
    circleRzHom z = circleRz z :=
  rfl

/-- The determinant-one diagonal circle varies continuously. -/
theorem continuous_circleRz : Continuous circleRz := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · change Continuous fun z : Circle => (((z⁻¹ : Circle) : ℂ))
    exact continuous_subtype_val.comp continuous_inv
  · change Continuous fun _ : Circle => (0 : ℂ)
    exact continuous_const
  · change Continuous fun _ : Circle => (0 : ℂ)
    exact continuous_const
  · change Continuous fun z : Circle => (z : ℂ)
    exact continuous_subtype_val

/-- A rotation circle around the image of the `z` axis under conjugation by
`Q`.  Its additive parameter is the rotation half-angle. -/
noncomputable def axisCircle (Q : U2)
    (x : AddCircle (2 * Real.pi)) : U2 :=
  Q * circleRz (AddCircle.toCircle x) * Q⁻¹

theorem continuous_axisCircle (Q : U2) :
    Continuous (axisCircle Q) := by
  unfold axisCircle
  exact
    ((continuous_circleRz.comp AddCircle.continuous_toCircle).const_mul Q).mul_const Q⁻¹

theorem axisCircle_zsmul (Q : U2)
    (x : AddCircle (2 * Real.pi)) (z : ℤ) :
    axisCircle Q (z • x) = (axisCircle Q x) ^ z := by
  rw [axisCircle, AddCircle.toCircle_zsmul]
  have hrz := map_zpow circleRzHom (AddCircle.toCircle x) z
  change
    circleRz (AddCircle.toCircle x ^ z) =
      circleRz (AddCircle.toCircle x) ^ z at hrz
  rw [hrz]
  change
    Q * circleRz (AddCircle.toCircle x) ^ z * Q⁻¹ =
      (axisCircle Q x) ^ z
  rw [axisCircle]
  simpa only [MulAut.conj_apply] using
    (map_zpow (MulAut.conj Q) (circleRz (AddCircle.toCircle x)) z)

theorem addCircle_toCircle_coe (θ : ℝ) :
    AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) =
      Circle.exp θ := by
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem circleRz_exp (θ : ℝ) :
    circleRz (Circle.exp θ) = rz (2 * θ) := by
  apply Subtype.ext
  rw [coe_rz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleRz, Circle.coe_exp]
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem axisCircle_coe (Q : U2) (θ : ℝ) :
    axisCircle Q (θ : AddCircle (2 * Real.pi)) =
      Q * rz (2 * θ) * Q⁻¹ := by
  simp [axisCircle, addCircle_toCircle_coe, circleRz_exp]

/-! ## Density of the hard rotation axis -/

/-- The distinguished irrational rotation is the selected point on the
`hardQ`-conjugated rotation circle. -/
theorem axisCircle_hardAlpha :
    axisCircle hardQ
        (hardAlpha : AddCircle (2 * Real.pi)) =
      hardV := by
  rw [axisCircle_coe]
  exact hardV_eq_hardQ_conj_rz.symm

/-- Irrational powers of the hard word fill its entire rotation circle in
the projective closure. -/
theorem axisCircle_hardQ_mem_projectiveHTClosure
    (x : AddCircle (2 * Real.pi)) :
    axisCircle hardQ x ∈ projectiveHTClosure := by
  apply closedSubgroup_contains_circle_of_irrational_orbit
    (p := 2 * Real.pi) (a := hardAlpha)
    projectiveHTClosure isClosed_projectiveHTClosure
    (axisCircle hardQ) (continuous_axisCircle hardQ)
  · intro z
    rw [axisCircle_zsmul, axisCircle_hardAlpha]
    exact projectiveHTClosure.zpow_mem
      hardV_mem_projectiveHTClosure z
  · simpa [hardAlpha] using
      irrational_arccos_quarter_div_two_pi

/-- Every rotation around the hard axis lies in the projective closure. -/
theorem hardQ_conj_rz_mem_projectiveHTClosure (θ : ℝ) :
    hardQ * rz θ * hardQ⁻¹ ∈ projectiveHTClosure := by
  have h :=
    axisCircle_hardQ_mem_projectiveHTClosure
      ((θ / 2 : ℝ) : AddCircle (2 * Real.pi))
  simpa [axisCircle_coe, show 2 * (θ / 2) = θ by ring] using h

/-- Conjugating the hard axis by the Clifford `x` quarter-turn converts its
`z` rotations into `y` rotations. -/
theorem rx_pi_div_two_conj_hardQ_rz (θ : ℝ) :
    rx (Real.pi / 2) *
          (hardQ * rz θ * hardQ⁻¹) *
          (rx (Real.pi / 2))⁻¹ =
      hardQ * ry (-θ) * hardQ⁻¹ := by
  calc
    rx (Real.pi / 2) *
          (hardQ * rz θ * hardQ⁻¹) *
          (rx (Real.pi / 2))⁻¹ =
        (rx (Real.pi / 2) * hardQ) * rz θ *
          (hardQ⁻¹ * (rx (Real.pi / 2))⁻¹) := by
      group
    _ =
        (hardQ * rx (Real.pi / 2)) * rz θ *
          ((rx (Real.pi / 2))⁻¹ * hardQ⁻¹) := by
      simp only [hardQ, rx_inv]
      rw [rx_commute (Real.pi / 2) hardBeta,
        rx_commute (-hardBeta) (-(Real.pi / 2))]
    _ =
        hardQ *
          (rx (Real.pi / 2) * rz θ *
            (rx (Real.pi / 2))⁻¹) *
          hardQ⁻¹ := by
      group
    _ = hardQ * ry (-θ) * hardQ⁻¹ := by
      rw [rx_inv, rx_pi_div_two_conj_rz]

/-- The Clifford quarter-turn supplies a second, transverse Euler axis. -/
theorem hardQ_conj_ry_mem_projectiveHTClosure (θ : ℝ) :
    hardQ * ry θ * hardQ⁻¹ ∈ projectiveHTClosure := by
  have hconj :
      rx (Real.pi / 2) *
            (hardQ * rz (-θ) * hardQ⁻¹) *
            (rx (Real.pi / 2))⁻¹ ∈
          projectiveHTClosure :=
    projectiveHTClosure.mul_mem
      (projectiveHTClosure.mul_mem
        rx_pi_div_two_mem_projectiveHTClosure
        (hardQ_conj_rz_mem_projectiveHTClosure (-θ)))
      (projectiveHTClosure.inv_mem
        rx_pi_div_two_mem_projectiveHTClosure)
  rw [rx_pi_div_two_conj_hardQ_rz] at hconj
  simpa using hconj

/-! ## Assembly with Euler decomposition -/

/-- Scalar unitaries are central in `U(2)`. -/
theorem phaseUnitary_comm (z : Circle) (U : U2) :
    (circleToUnitary z • (1 : U2)) * U =
      U * (circleToUnitary z • (1 : U2)) := by
  apply Subtype.ext
  change
    ((z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  simp

/-- A subgroup containing every phase and two common conjugates of the Euler
`z` and `y` axes is all of `U(2)`. -/
theorem subgroup_eq_top_of_phase_conj_rz_ry
    (S : Subgroup U2) (Q : U2)
    (hphase :
      ∀ z : Circle, circleToUnitary z • (1 : U2) ∈ S)
    (hrz : ∀ θ : ℝ, Q * rz θ * Q⁻¹ ∈ S)
    (hry : ∀ θ : ℝ, Q * ry θ * Q⁻¹ ∈ S) :
    S = ⊤ := by
  apply le_antisymm le_top
  intro U _
  obtain ⟨z, α, β, γ, hVmat⟩ :=
    exists_euler_zyz (Q⁻¹ * U * Q)
  let P : U2 := circleToUnitary z • (1 : U2)
  have hV :
      Q⁻¹ * U * Q = P * (rz α * ry β * rz γ) := by
    apply Subtype.ext
    change
      ((Q⁻¹ * U * Q : U2) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (((rz α : U2) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((ry β : U2) : Matrix (Fin 2) (Fin 2) ℂ) *
              ((rz γ : U2) : Matrix (Fin 2) (Fin 2) ℂ))
    simpa [P] using hVmat
  have hconj :
      Q * (rz α * ry β * rz γ) * Q⁻¹ =
        (Q * rz α * Q⁻¹) *
          (Q * ry β * Q⁻¹) *
            (Q * rz γ * Q⁻¹) := by
    group
  have hU :
      U =
        P *
          ((Q * rz α * Q⁻¹) *
            (Q * ry β * Q⁻¹) *
              (Q * rz γ * Q⁻¹)) := by
    calc
      U = Q * (Q⁻¹ * U * Q) * Q⁻¹ := by group
      _ = Q * (P * (rz α * ry β * rz γ)) * Q⁻¹ := by
        rw [hV]
      _ = P * (Q * (rz α * ry β * rz γ) * Q⁻¹) := by
        rw [← mul_assoc Q P (rz α * ry β * rz γ)]
        rw [show Q * P = P * Q from (phaseUnitary_comm z Q).symm]
        simp only [mul_assoc]
      _ = P *
          ((Q * rz α * Q⁻¹) *
            (Q * ry β * Q⁻¹) *
              (Q * rz γ * Q⁻¹)) := by
        rw [hconj]
  rw [hU]
  exact S.mul_mem (hphase z)
    (S.mul_mem (S.mul_mem (hrz α) (hry β)) (hrz γ))

/-- For the projective `H`/`T` closure global phases are already present, so
two conjugated Euler axes suffice. -/
theorem projectiveHTClosure_eq_top_of_conj_axes
    (Q : U2)
    (hrz :
      ∀ θ : ℝ, Q * rz θ * Q⁻¹ ∈ projectiveHTClosure)
    (hry :
      ∀ θ : ℝ, Q * ry θ * Q⁻¹ ∈ projectiveHTClosure) :
    projectiveHTClosure = ⊤ :=
  subgroup_eq_top_of_phase_conj_rz_ry projectiveHTClosure Q
    (fun z =>
      projectiveHTSubgroup_le_closure
        (globalPhase_mem_projectiveHTSubgroup z))
    hrz hry

/-- Once projective `H`/`T` words are topologically dense, every one-qubit
unitary has a word within every positive `L²` operator-norm tolerance. -/
theorem exists_htWord_approx_of_closure_eq_top
    (hclosure : projectiveHTClosure = ⊤)
    (U : U2) {ε : ℝ} (hε : 0 < ε) :
    ∃ word : HTWord, ApproxPhaseEq ε (denoteHTWord word) U := by
  open scoped Matrix.Norms.L2Operator in
    have hU : U ∈ closure (projectiveHTSubgroup : Set U2) := by
      change U ∈ projectiveHTClosure
      rw [hclosure]
      trivial
    let ball : Set U2 :=
      {V | ‖(V : Matrix (Fin 2) (Fin 2) ℂ) -
        (U : Matrix (Fin 2) (Fin 2) ℂ)‖ < ε}
    have hopen : IsOpen ball := by
      apply isOpen_lt
      · exact continuous_norm.comp
          (continuous_subtype_val.sub continuous_const)
      · exact continuous_const
    have hmem : U ∈ ball := by
      simpa [ball] using hε
    rcases (mem_closure_iff.1 hU) ball hopen hmem with
      ⟨V, hVball, hVK⟩
    rcases hVK with ⟨word, hphase⟩
    refine ⟨word, ?_⟩
    have hVU : ApproxPhaseEq ε V U := by
      refine ⟨1, ?_⟩
      simpa [ball] using hVball
    exact ApproxPhaseEq.phaseEq_trans hphase.symm hVU

/-! ## Public one-qubit density theorem -/

/-- Projective `H`/`T` words are dense in the full one-qubit unitary group. -/
theorem projectiveHTClosure_eq_top :
    projectiveHTClosure = ⊤ :=
  projectiveHTClosure_eq_top_of_conj_axes hardQ
    hardQ_conj_rz_mem_projectiveHTClosure
    hardQ_conj_ry_mem_projectiveHTClosure

/-- Every one-qubit unitary can be approximated, up to global phase, by a
finite chronological word using only `H` and `T`. -/
theorem exists_htWord_approx
    (U : U2) {ε : ℝ} (hε : 0 < ε) :
    ∃ word : HTWord,
      ApproxPhaseEq ε (denoteHTWord word) U :=
  exists_htWord_approx_of_closure_eq_top
    projectiveHTClosure_eq_top U hε

end QuantumCircuit
