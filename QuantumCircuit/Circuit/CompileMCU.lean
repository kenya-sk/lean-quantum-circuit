import QuantumCircuit.Circuit.NegativeControls
import QuantumCircuit.Circuit.UnitarySqrt
import QuantumCircuit.Circuit.ControlledU

/-!
# Ancilla-free compilation of multi-controlled unitaries

Positive controls are eliminated recursively without ancillary wires.  With no
controls, `U` is emitted as an ordinary one-qubit gate; with one control, the
two-CNOT A-B-C compiler is used.

For two or more controls, select the first control `b` and call the remaining
list `R`; control order is semantically irrelevant.  Choose a unitary square
root `V` with `V² = U`, then emit the following five stages in chronological
order:

1. apply `V` to the target, controlled by `b`;
2. apply `X` to `b`, controlled by every wire in `R`;
3. apply `V⁻¹` to the target, controlled by the current value of `b`;
4. repeat the `R`-controlled `X`, restoring `b`;
5. apply `V` to the target, controlled by every wire in `R`.

If `R` is not fully enabled, stages 2, 4, and 5 do nothing, while stages 1 and
3 either both do nothing or cancel as `V⁻¹V = 1`.  If `R` is fully enabled
but `b` was initially false, the two controlled `X` gates temporarily enable
stage 3 and stages 3 and 5 cancel as `VV⁻¹ = 1`.  Only when `b` and every
control in `R` are initially true does stage 1 apply `V`, stage 3 get disabled
by the temporary toggle of `b`, and stage 5 apply the second `V`, giving
`V² = U`.  The two toggles always restore `b`.

Every gate controlled by `R` has one fewer control than the original gate, so
the construction recurses on the control-list length.  Arbitrary negative
controls are first converted to positive controls by the surrounding
normalization pass.
-/

namespace QuantumCircuit

/-! ## Recursive compiler -/

/-- Internal positive-control compiler, recursive in the control-list length. -/
private noncomputable def compilePositiveAux {n : ℕ}
    (controls : List (Fin n)) (controls_nodup : controls.Nodup)
    (target : Fin n) (target_not_control : target ∉ controls)
    (block : U2) : U2Circuit n :=
  match controls with
  | [] => [.single target block]
  | [b] =>
      have hbt : b ≠ target := by
        intro h
        apply target_not_control
        simp [h]
      compileControlledU b target hbt block
  | b :: c :: controls =>
      have hnodupTail : (c :: controls).Nodup :=
        (List.nodup_cons.mp controls_nodup).2
      have hbTail : b ∉ c :: controls :=
        (List.nodup_cons.mp controls_nodup).1
      have htargetTail : target ∉ c :: controls := by
        intro hmem
        exact target_not_control (List.mem_cons_of_mem b hmem)
      have hbt : b ≠ target := by
        intro h
        apply target_not_control
        simp [h]
      let V := unitarySqrt block
      compileControlledU b target hbt V ++
        compilePositiveAux (c :: controls) hnodupTail b hbTail pauliX ++
        compileControlledU b target hbt V⁻¹ ++
        compilePositiveAux (c :: controls) hnodupTail b hbTail pauliX ++
        compilePositiveAux (c :: controls) hnodupTail target htargetTail V
termination_by controls.length
decreasing_by all_goals simp_wf

/-- Compile a positive multi-controlled unitary to `U(2)` gates and CNOTs.

The output type contains neither a multi-controlled primitive nor an ancilla.
-/
noncomputable def compilePositiveMCU {n : ℕ} (gate : PositiveMCU n) : U2Circuit n :=
  compilePositiveAux gate.controls gate.controls_nodup gate.target
    gate.target_not_control gate.block

/-! ## Basis permutation of a positive controlled X -/

/-- Whether every positive control of `gate` is set on a basis state. -/
private def positiveEnabled {n : ℕ} (gate : PositiveMCU n) (x : Basis n) : Bool :=
  gate.toMCU.controlsSatisfied (basisTargetEquiv gate.target x).2

/-- Basis-state characterization of `positiveEnabled`. -/
private theorem positiveEnabled_eq_true_iff {n : ℕ} (gate : PositiveMCU n)
    (x : Basis n) :
    positiveEnabled gate x = true ↔ ∀ wire ∈ gate.controls, x wire = true := by
  unfold positiveEnabled
  change gate.toMCU.controlsSatisfied
      (basisTargetEquiv gate.toMCU.target x).2 = true ↔
    ∀ wire ∈ gate.controls, x wire = true
  rw [MCU.controlsSatisfied_basis_iff]
  constructor
  · intro h wire hmem
    have hw := h (ControlLiteral.positive wire) (by
      rw [PositiveMCU.toMCU_controls]
      exact List.mem_map.mpr ⟨wire, hmem, rfl⟩)
    simpa using hw
  · intro h literal hmem
    rw [PositiveMCU.toMCU_controls] at hmem
    rcases List.mem_map.mp hmem with ⟨wire, hwire, rfl⟩
    exact h wire hwire

/-- Equal control bits give equal positive-control predicates. -/
private theorem positiveEnabled_eq_of_controls_eq {n : ℕ} (gate : PositiveMCU n)
    (x y : Basis n) (h : ∀ wire ∈ gate.controls, x wire = y wire) :
    positiveEnabled gate x = positiveEnabled gate y := by
  apply Bool.eq_iff_iff.mpr
  rw [positiveEnabled_eq_true_iff, positiveEnabled_eq_true_iff]
  constructor <;> intro hs wire hmem
  · rw [← h wire hmem]
    exact hs wire hmem
  · rw [h wire hmem]
    exact hs wire hmem

/-- Toggle the target of `gate` exactly when all its positive controls hold. -/
private def positiveToggle {n : ℕ} (gate : PositiveMCU n) (x : Basis n) : Basis n :=
  if positiveEnabled gate x then toggleBasis gate.target x else x

/-- Toggling the target does not change the positive-control predicate. -/
private theorem positiveEnabled_toggleBasis {n : ℕ} (gate : PositiveMCU n)
    (x : Basis n) :
    positiveEnabled gate (toggleBasis gate.target x) = positiveEnabled gate x := by
  apply positiveEnabled_eq_of_controls_eq
  intro wire hmem
  exact toggleBasis_apply_of_ne gate.target wire
    (fun h => gate.target_not_control (h ▸ hmem)) x

/-- The controlled target toggle is an involution. -/
private theorem positiveToggle_involutive {n : ℕ} (gate : PositiveMCU n)
    (x : Basis n) : positiveToggle gate (positiveToggle gate x) = x := by
  by_cases h : positiveEnabled gate x = true
  · have ht : positiveToggle gate x = toggleBasis gate.target x := by
      simp [positiveToggle, h]
    rw [ht]
    have h' : positiveEnabled gate (toggleBasis gate.target x) = true := by
      rw [positiveEnabled_toggleBasis, h]
    simp [positiveToggle, h', toggleBasis_involutive]
  · have ht : positiveToggle gate x = x := by simp [positiveToggle, h]
    simp [positiveToggle, h]

/-- `positiveToggle` changes no wire other than its target. -/
private theorem positiveToggle_apply_of_ne {n : ℕ} (gate : PositiveMCU n)
    (x : Basis n) (wire : Fin n) (hwire : wire ≠ gate.target) :
    positiveToggle gate x wire = x wire := by
  by_cases h : positiveEnabled gate x = true
  · simp [positiveToggle, h, toggleBasis_apply_of_ne gate.target wire hwire]
  · simp [positiveToggle, h]

/-- Splitting a controlled toggle exposes its toggled bit and unchanged rest. -/
private theorem basisTargetEquiv_positiveToggle {n : ℕ} (gate : PositiveMCU n)
    (x : Basis n) :
    basisTargetEquiv gate.target (positiveToggle gate x) =
      (boolFinEquiv
          (if positiveEnabled gate x then !(x gate.target) else x gate.target),
        (basisTargetEquiv gate.target x).2) := by
  by_cases h : positiveEnabled gate x = true
  · simp [positiveToggle, h]
  · have ht : positiveToggle gate x = x := by simp [positiveToggle, h]
    rw [ht]
    simp only [h]
    apply Prod.ext <;> rfl

/-- A positive-controlled Pauli `X` is the permutation `positiveToggle`. -/
private theorem denotePositivePauliX_apply {n : ℕ} (gate : PositiveMCU n)
    (hblock : gate.block = pauliX) (y x : Basis n) :
    denotePositiveMCU gate y x = if y = positiveToggle gate x then 1 else 0 := by
  rw [denotePositiveMCU_eq_denoteMCU, denoteMCU_apply]
  change
    (if (basisTargetEquiv gate.target y).2 = (basisTargetEquiv gate.target x).2 then
      (if positiveEnabled gate y then gate.block else 1)
        (boolFinEquiv (y gate.target)) (boolFinEquiv (x gate.target))
    else 0) = if y = positiveToggle gate x then 1 else 0
  by_cases hrest :
      (basisTargetEquiv gate.target y).2 = (basisTargetEquiv gate.target x).2
  · rw [if_pos hrest]
    have henabled : positiveEnabled gate y = positiveEnabled gate x := by
      unfold positiveEnabled
      rw [hrest]
    have heq :
        y = positiveToggle gate x ↔
          y gate.target =
            if positiveEnabled gate x then !(x gate.target) else x gate.target := by
      constructor
      · intro hy
        subst y
        have hs := congrArg Prod.fst (basisTargetEquiv_positiveToggle gate x)
        exact boolFinEquiv.injective hs
      · intro hbit
        apply (basisTargetEquiv gate.target).injective
        apply Prod.ext
        · have hs := congrArg Prod.fst (basisTargetEquiv_positiveToggle gate x)
          have ht : positiveToggle gate x gate.target =
              if positiveEnabled gate x then !(x gate.target) else x gate.target :=
            boolFinEquiv.injective hs
          exact congrArg boolFinEquiv (hbit.trans ht.symm)
        · have hs := congrArg Prod.snd (basisTargetEquiv_positiveToggle gate x)
          exact hrest.trans hs.symm
    rw [henabled]
    by_cases h : positiveEnabled gate x = true
    · rw [if_pos h, hblock, pauliX_bool_apply]
      simp [heq, h]
    · simp only [h]
      have hf : positiveEnabled gate x = false := Bool.eq_false_of_not_eq_true h
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (boolFinEquiv (y gate.target)) (boolFinEquiv (x gate.target)) =
        if y = positiveToggle gate x then 1 else 0
      rw [Matrix.one_apply]
      simp [heq, h, (boolFinEquiv).apply_eq_iff_eq]
  · rw [if_neg hrest]
    have hne : y ≠ positiveToggle gate x := by
      intro hy
      subst y
      have hs := congrArg Prod.snd (basisTargetEquiv_positiveToggle gate x)
      exact hrest hs
    simp [hne]

/-! ## Permutation multiplication -/

/-- Right multiplication by a controlled-X permutation permutes columns. -/
private theorem mul_denotePositivePauliX_apply {n : ℕ} (gate : PositiveMCU n)
    (hblock : gate.block = pauliX) (A : Matrix (Basis n) (Basis n) ℂ)
    (x y : Basis n) :
    (A * (denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ)) x y =
      A x (positiveToggle gate y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (positiveToggle gate y)]
  · rw [denotePositivePauliX_apply gate hblock]
    simp
  · intro z _ hne
    rw [denotePositivePauliX_apply gate hblock, if_neg hne]
    simp
  · simp

/-- Left multiplication by a controlled-X permutation permutes rows. -/
private theorem denotePositivePauliX_mul_apply {n : ℕ} (gate : PositiveMCU n)
    (hblock : gate.block = pauliX) (A : Matrix (Basis n) (Basis n) ℂ)
    (x y : Basis n) :
    ((denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ) * A) x y =
      A (positiveToggle gate x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (positiveToggle gate x)]
  · rw [denotePositivePauliX_apply gate hblock]
    simp [positiveToggle_involutive]
  · intro z _ hne
    rw [denotePositivePauliX_apply gate hblock]
    have hx : x ≠ positiveToggle gate z := by
      intro hx
      apply hne
      have := congrArg (positiveToggle gate) hx
      simpa only [positiveToggle_involutive] using this.symm
    rw [if_neg hx]
    simp
  · simp

/-- Conjugating by a controlled-X permutation applies its involution to both indices. -/
private theorem denotePositivePauliX_conj_apply {n : ℕ} (gate : PositiveMCU n)
    (hblock : gate.block = pauliX) (A : Matrix (Basis n) (Basis n) ℂ)
    (x y : Basis n) :
    (((denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ) * A) *
        (denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ)) x y =
      A (positiveToggle gate x) (positiveToggle gate y) := by
  rw [mul_denotePositivePauliX_apply gate hblock,
    denotePositivePauliX_mul_apply gate hblock]

/-! ## Moving a controlled-X across a different target split -/

/-- The induced permutation of the non-`target` coordinates.  The representative
with target bit `false` is harmless because `target` is not a control. -/
private def positiveToggleRest {n : ℕ} (gate : PositiveMCU n)
    (target : Fin n) (rest : TargetRest n target) : TargetRest n target :=
  (basisTargetEquiv target
      (positiveToggle gate ((basisTargetEquiv target).symm (0, rest)))).2

/-- Reconstructing a state from its target split preserves every non-target bit. -/
private theorem basisTargetEquiv_symm_apply_of_ne {n : ℕ} (target wire : Fin n)
    (hwire : wire ≠ target) (bit : Fin 2) (rest : TargetRest n target) :
    (basisTargetEquiv target).symm (bit, rest) wire = rest ⟨wire, hwire⟩ := by
  simp [basisTargetEquiv, hwire]

/-- The induced rest permutation agrees with toggling any full state carrying
that rest assignment. -/
private theorem basisTargetEquiv_positiveToggle_snd {n : ℕ}
    (gate : PositiveMCU n) (target : Fin n)
    (htarget : target ∉ gate.controls) (x : Basis n) :
    (basisTargetEquiv target (positiveToggle gate x)).2 =
      positiveToggleRest gate target (basisTargetEquiv target x).2 := by
  let x₀ : Basis n :=
    (basisTargetEquiv target).symm (0, (basisTargetEquiv target x).2)
  have hx₀ (wire : Fin n) (hwire : wire ≠ target) : x₀ wire = x wire := by
    change (basisTargetEquiv target).symm
        (0, (basisTargetEquiv target x).2) wire = x wire
    rw [basisTargetEquiv_symm_apply_of_ne target wire hwire]
    rfl
  have henabled : positiveEnabled gate x₀ = positiveEnabled gate x := by
    apply positiveEnabled_eq_of_controls_eq
    intro wire hmem
    exact hx₀ wire (fun h => htarget (h ▸ hmem))
  funext wire
  change positiveToggle gate x wire.1 = positiveToggle gate x₀ wire.1
  unfold positiveToggle
  rw [henabled]
  by_cases h : positiveEnabled gate x = true
  · simp only [h, ↓reduceIte]
    by_cases hwg : wire.1 = gate.target
    · have hne : gate.target ≠ target := fun hgt => wire.2 (hwg.trans hgt)
      rw [hwg, toggleBasis_apply_self, toggleBasis_apply_self,
        hx₀ gate.target hne]
    · rw [toggleBasis_apply_of_ne gate.target wire.1 hwg,
        toggleBasis_apply_of_ne gate.target wire.1 hwg]
      exact (hx₀ wire.1 wire.2).symm
  · simp only [h]
    exact (hx₀ wire.1 wire.2).symm

/-- A controlled toggle on another wire leaves the selected target bit fixed. -/
private theorem positiveToggle_external_target {n : ℕ}
    (gate : PositiveMCU n) (target : Fin n) (hne : target ≠ gate.target)
    (x : Basis n) : positiveToggle gate x target = x target :=
  positiveToggle_apply_of_ne gate x target hne

/-- The rest-coordinate action is itself an involution. -/
private theorem positiveToggleRest_involutive {n : ℕ}
    (gate : PositiveMCU n) (target : Fin n)
    (hne : target ≠ gate.target) (htarget : target ∉ gate.controls)
    (rest : TargetRest n target) :
    positiveToggleRest gate target (positiveToggleRest gate target rest) = rest := by
  let x : Basis n := (basisTargetEquiv target).symm (0, rest)
  have hxsplit : basisTargetEquiv target x = (0, rest) :=
    (basisTargetEquiv target).apply_symm_apply _
  have hbit : positiveToggle gate x target = false := by
    rw [positiveToggle_external_target gate target hne]
    have hs := congrArg Prod.fst hxsplit
    exact boolFinEquiv.injective hs
  have hsplit : basisTargetEquiv target (positiveToggle gate x) =
      (0, positiveToggleRest gate target rest) := by
    apply Prod.ext
    · simp [hbit]
    · rw [basisTargetEquiv_positiveToggle_snd gate target htarget x,
        hxsplit]
  have hstate :
      (basisTargetEquiv target).symm
          (0, positiveToggleRest gate target rest) = positiveToggle gate x := by
    apply (basisTargetEquiv target).injective
    rw [(basisTargetEquiv target).apply_symm_apply]
    exact hsplit.symm
  calc
    positiveToggleRest gate target (positiveToggleRest gate target rest) =
        (basisTargetEquiv target
          (positiveToggle gate
            ((basisTargetEquiv target).symm
              (0, positiveToggleRest gate target rest)))).2 := rfl
    _ = (basisTargetEquiv target
          (positiveToggle gate (positiveToggle gate x))).2 := by rw [hstate]
    _ = (basisTargetEquiv target x).2 := by rw [positiveToggle_involutive]
    _ = rest := congrArg Prod.snd hxsplit

/-- Equality of induced rest assignments is reflected as well as preserved. -/
private theorem positiveToggleRest_injective {n : ℕ}
    (gate : PositiveMCU n) (target : Fin n)
    (hne : target ≠ gate.target) (htarget : target ∉ gate.controls) :
    Function.Injective (positiveToggleRest gate target) := by
  intro r s hrs
  have := congrArg (positiveToggleRest gate target) hrs
  simpa only [positiveToggleRest_involutive gate target hne htarget] using this

/-! ## Target-block algebra -/

/-- Multiplication of target-block families is pointwise multiplication. -/
private theorem targetBlockUnitary_mul_local {n : ℕ} (target : Fin n)
    (F G : TargetRest n target → U2) :
    targetBlockUnitary target F * targetBlockUnitary target G =
      targetBlockUnitary target (fun rest => F rest * G rest) := by
  unfold targetBlockUnitary
  rw [← UMat.reindex_mul]
  congr 1
  apply Subtype.ext
  change Matrix.blockDiagonal (fun rest => (F rest : Matrix (Fin 2) (Fin 2) ℂ)) *
      Matrix.blockDiagonal (fun rest => (G rest : Matrix (Fin 2) (Fin 2) ℂ)) =
    Matrix.blockDiagonal (fun rest =>
      (F rest : Matrix (Fin 2) (Fin 2) ℂ) *
        (G rest : Matrix (Fin 2) (Fin 2) ℂ))
  exact (Matrix.blockDiagonal_mul _ _).symm

/-- Pointwise equal block families define equal target-block unitaries. -/
private theorem targetBlockUnitary_congr_local {n : ℕ} (target : Fin n)
    {F G : TargetRest n target → U2} (h : ∀ rest, F rest = G rest) :
    targetBlockUnitary target F = targetBlockUnitary target G := by
  rw [show F = G from funext h]

/-- Conjugation by a positive controlled-X transports the selected block family
along the induced rest permutation. -/
private theorem positivePauliX_conj_targetBlock {n : ℕ}
    (gate : PositiveMCU n) (hblock : gate.block = pauliX)
    (target : Fin n) (hne : target ≠ gate.target)
    (htarget : target ∉ gate.controls) (F : TargetRest n target → U2) :
    (denotePositiveMCU gate * targetBlockUnitary target F) *
        denotePositiveMCU gate =
      targetBlockUnitary target
        (fun rest => F (positiveToggleRest gate target rest)) := by
  apply Matrix.UnitaryGroup.ext
  intro x y
  change ((((denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ) *
      (targetBlockUnitary target F : Matrix (Basis n) (Basis n) ℂ)) *
      (denotePositiveMCU gate : Matrix (Basis n) (Basis n) ℂ)) x y) =
    (targetBlockUnitary target
      (fun rest => F (positiveToggleRest gate target rest)) :
        Matrix (Basis n) (Basis n) ℂ) x y
  rw [denotePositivePauliX_conj_apply gate hblock,
    targetBlockUnitary_apply, targetBlockUnitary_apply]
  rw [basisTargetEquiv_positiveToggle_snd gate target htarget x,
    basisTargetEquiv_positiveToggle_snd gate target htarget y]
  by_cases hrest :
      (basisTargetEquiv target x).2 = (basisTargetEquiv target y).2
  · have hrest' :
        positiveToggleRest gate target (basisTargetEquiv target x).2 =
          positiveToggleRest gate target (basisTargetEquiv target y).2 :=
      congrArg (positiveToggleRest gate target) hrest
    rw [if_pos hrest', if_pos hrest]
    simp only [basisTargetEquiv_fst]
    rw [positiveToggle_external_target gate target hne x,
      positiveToggle_external_target gate target hne y]
  · have hrest' :
        positiveToggleRest gate target (basisTargetEquiv target x).2 ≠
          positiveToggleRest gate target (basisTargetEquiv target y).2 :=
      fun h => hrest (positiveToggleRest_injective gate target hne htarget h)
    rw [if_neg hrest', if_neg hrest]

/-! ## The five-stage identity -/

/-- Package raw positive-control data as a `PositiveMCU`. -/
private def positiveGate {n : ℕ} (controls : List (Fin n))
    (controls_nodup : controls.Nodup) (target : Fin n)
    (target_not_control : target ∉ controls) (block : U2) : PositiveMCU n where
  controls := controls
  controls_nodup := controls_nodup
  target := target
  target_not_control := target_not_control
  block := block

/-- A positive MCU is definitionally a target-block family. -/
private theorem denotePositiveMCU_targetBlock {n : ℕ} (gate : PositiveMCU n) :
    denotePositiveMCU gate =
      targetBlockUnitary gate.target (fun rest =>
        if gate.toMCU.controlsSatisfied rest then gate.block else 1) :=
  rfl

/-- Pointwise two-dimensional calculation underlying the ancilla-free recursion. -/
private theorem fiveStage_block_identity {n : ℕ}
    (b target : Fin n) (hbt : b ≠ target) (controls : List (Fin n))
    (hnodup : controls.Nodup) (hb : b ∉ controls)
    (htarget : target ∉ controls) (V U : U2) (hVU : V * V = U)
    (rest : TargetRest n target) :
    let gX := positiveGate controls hnodup b hb pauliX
    let gV := positiveGate controls hnodup target htarget V
    let gFull := positiveGate (b :: controls) (List.nodup_cons.mpr ⟨hb, hnodup⟩)
      target (by simpa using And.intro hbt.symm htarget) U
    (if gV.toMCU.controlsSatisfied rest then V else 1) *
        (if (positiveToggleRest gX target rest) ⟨b, hbt⟩ then V⁻¹ else 1) *
        (if rest ⟨b, hbt⟩ then V else 1) =
      (if gFull.toMCU.controlsSatisfied rest then U else 1) := by
  dsimp only
  let gX := positiveGate controls hnodup b hb pauliX
  let gV := positiveGate controls hnodup target htarget V
  let gFull := positiveGate (b :: controls)
    (List.nodup_cons.mpr ⟨hb, hnodup⟩) target
      (by simpa using And.intro hbt.symm htarget) U
  let x : Basis n := (basisTargetEquiv target).symm (0, rest)
  have hxsplit : basisTargetEquiv target x = (0, rest) :=
    (basisTargetEquiv target).apply_symm_apply _
  have hxbit : x b = rest ⟨b, hbt⟩ := by
    exact basisTargetEquiv_symm_apply_of_ne target b hbt 0 rest
  have hsame : positiveEnabled gX x = positiveEnabled gV x := by
    apply Bool.eq_iff_iff.mpr
    rw [positiveEnabled_eq_true_iff, positiveEnabled_eq_true_iff]
    rfl
  have hV : positiveEnabled gV x = gV.toMCU.controlsSatisfied rest := by
    unfold positiveEnabled
    change gV.toMCU.controlsSatisfied (basisTargetEquiv target x).2 = _
    rw [hxsplit]
  have henabled : positiveEnabled gX x = gV.toMCU.controlsSatisfied rest :=
    hsame.trans hV
  have hfullSplit :
      positiveEnabled gFull x = gFull.toMCU.controlsSatisfied rest := by
    unfold positiveEnabled
    change gFull.toMCU.controlsSatisfied (basisTargetEquiv target x).2 = _
    rw [hxsplit]
  have hfull : gFull.toMCU.controlsSatisfied rest =
      (rest ⟨b, hbt⟩ && gV.toMCU.controlsSatisfied rest) := by
    apply Bool.eq_iff_iff.mpr
    rw [← hfullSplit, positiveEnabled_eq_true_iff, Bool.and_eq_true,
      ← hxbit, ← henabled, positiveEnabled_eq_true_iff]
    change (∀ wire ∈ b :: controls, x wire = true) ↔
      x b = true ∧ ∀ wire ∈ controls, x wire = true
    simp only [List.forall_mem_cons]
  have htoggle : (positiveToggleRest gX target rest) ⟨b, hbt⟩ =
      if gV.toMCU.controlsSatisfied rest then !rest ⟨b, hbt⟩
      else rest ⟨b, hbt⟩ := by
    change positiveToggle gX x b = _
    unfold positiveToggle
    rw [henabled]
    by_cases h : gV.toMCU.controlsSatisfied rest = true
    · simp only [h, ↓reduceIte]
      change toggleBasis b x b = !rest ⟨b, hbt⟩
      rw [toggleBasis_apply_self, hxbit]
    · simp only [h]
      exact hxbit
  rw [hfull, htoggle]
  cases ha : gV.toMCU.controlsSatisfied rest <;>
    cases hbval : rest ⟨b, hbt⟩ <;> simp [hVU]

/-- Matrix form of the chronological five-stage positive-control reduction. -/
private theorem fiveStage_denotation {n : ℕ}
    (b target : Fin n) (hbt : b ≠ target) (controls : List (Fin n))
    (hnodup : controls.Nodup) (hb : b ∉ controls)
    (htarget : target ∉ controls) (V U : U2) (hVU : V * V = U) :
    let gX := positiveGate controls hnodup b hb pauliX
    let gV := positiveGate controls hnodup target htarget V
    let gFull := positiveGate (b :: controls) (List.nodup_cons.mpr ⟨hb, hnodup⟩)
      target (by simpa using And.intro hbt.symm htarget) U
    denotePositiveMCU gV *
          ((denotePositiveMCU gX *
              denoteMCU (MCU.controlled b target hbt true V⁻¹)) *
            denotePositiveMCU gX) *
        denoteMCU (MCU.controlled b target hbt true V) =
      denotePositiveMCU gFull := by
  dsimp only
  let gX := positiveGate controls hnodup b hb pauliX
  let gV := positiveGate controls hnodup target htarget V
  let gFull := positiveGate (b :: controls)
    (List.nodup_cons.mpr ⟨hb, hnodup⟩) target
      (by simpa using And.intro hbt.symm htarget) U
  rw [denoteMCU_controlled_eq_targetBlock b target hbt V⁻¹]
  rw [positivePauliX_conj_targetBlock gX (by rfl) target hbt.symm htarget]
  rw [denotePositiveMCU_targetBlock gV]
  rw [denoteMCU_controlled_eq_targetBlock b target hbt V]
  rw [denotePositiveMCU_targetBlock gFull]
  dsimp only [gV, gFull, positiveGate, PositiveMCU.toMCU]
  rw [targetBlockUnitary_mul_local, targetBlockUnitary_mul_local]
  apply targetBlockUnitary_congr_local
  intro rest
  simp only [controlledUFamily]
  exact fiveStage_block_identity b target hbt controls hnodup hb htarget V U hVU rest

/-! ## Correctness of the recursive compiler -/

/-- The internal recursion denotes the positive MCU built from the same raw data. -/
private theorem compilePositiveAux_correct {n : ℕ}
    (controls : List (Fin n)) (controls_nodup : controls.Nodup)
    (target : Fin n) (target_not_control : target ∉ controls) (block : U2) :
    denoteU2Circuit
        (compilePositiveAux controls controls_nodup target target_not_control block) =
      denotePositiveMCU
        (positiveGate controls controls_nodup target target_not_control block) := by
  induction controls generalizing target block with
  | nil =>
      rw [compilePositiveAux]
      simp only [denoteU2Circuit_cons, denoteU2Circuit_nil, denoteU2Gate_single,
        one_mul]
      rw [denotePositiveMCU_targetBlock]
      simp [positiveGate, PositiveMCU.toMCU, MCU.controlsSatisfied]
  | cons b tail ih =>
      cases tail with
      | nil =>
          have hbt : b ≠ target := by
            intro h
            apply target_not_control
            simp [h]
          rw [compilePositiveAux]
          change denoteU2Circuit (compileControlledU b target hbt block) = _
          rw [compileControlledU_correct]
          rfl
      | cons c controls =>
          have hnodupTail : (c :: controls).Nodup :=
            (List.nodup_cons.mp controls_nodup).2
          have hbTail : b ∉ c :: controls :=
            (List.nodup_cons.mp controls_nodup).1
          have htargetTail : target ∉ c :: controls := by
            intro hmem
            exact target_not_control (List.mem_cons_of_mem b hmem)
          have hbt : b ≠ target := by
            intro h
            apply target_not_control
            simp [h]
          let V := unitarySqrt block
          rw [compilePositiveAux]
          change denoteU2Circuit
              (compileControlledU b target hbt V ++
                compilePositiveAux (c :: controls) hnodupTail b hbTail pauliX ++
                compileControlledU b target hbt V⁻¹ ++
                compilePositiveAux (c :: controls) hnodupTail b hbTail pauliX ++
                compilePositiveAux (c :: controls) hnodupTail target htargetTail V) = _
          rw [denoteU2Circuit_append, denoteU2Circuit_append,
            denoteU2Circuit_append, denoteU2Circuit_append]
          rw [compileControlledU_correct b target hbt V,
            compileControlledU_correct b target hbt V⁻¹]
          rw [ih hnodupTail b hbTail pauliX,
            ih hnodupTail target htargetTail V]
          simpa only [mul_assoc] using
            (fiveStage_denotation b target hbt (c :: controls) hnodupTail hbTail
              htargetTail V block (unitarySqrt_sq block))

/-- Correctness of positive-control compilation. -/
theorem compilePositiveMCU_correct {n : ℕ} (gate : PositiveMCU n) :
    denoteU2Circuit (compilePositiveMCU gate) = denotePositiveMCU gate := by
  exact compilePositiveAux_correct gate.controls gate.controls_nodup gate.target
    gate.target_not_control gate.block

/-- When the controlled block is Pauli `X`, the compiled circuit has the
expected computational-basis action: it toggles the target exactly when all
positive controls are enabled. -/
theorem compilePositivePauliX_mulVec_ket {n : ℕ} (gate : PositiveMCU n)
    (hblock : gate.block = pauliX) (x : Basis n) :
    Matrix.mulVec
        (denoteU2Circuit (compilePositiveMCU gate) :
          Matrix (Basis n) (Basis n) ℂ)
        (ket x) =
      ket (if gate.toMCU.controlsSatisfied
          (basisTargetEquiv gate.toMCU.target x).2
        then toggleBasis gate.toMCU.target x else x) := by
  rw [compilePositiveMCU_correct]
  funext y
  rw [ket, Matrix.mulVec_single_one]
  change denotePositiveMCU gate y x = _
  rw [denotePositivePauliX_apply gate hblock]
  have htoggle :
      (if gate.toMCU.controlsSatisfied
          (basisTargetEquiv gate.toMCU.target x).2
        then toggleBasis gate.toMCU.target x else x) =
        positiveToggle gate x := by
    rfl
  rw [htoggle]
  by_cases h : y = positiveToggle gate x
  · subst y
    simp [ket]
  · simp [ket, h]

/-! ## Negative controls and chronological circuits -/

/-- Compile a chronological list of positive MCUs gate by gate. -/
private noncomputable def compilePositiveMCUCircuit {n : ℕ}
    (circuit : PositiveMCUCircuit n) : U2Circuit n :=
  circuit.flatMap compilePositiveMCU

/-- Gatewise positive compilation preserves chronological denotation. -/
private theorem compilePositiveMCUCircuit_correct {n : ℕ}
    (circuit : PositiveMCUCircuit n) :
    denoteU2Circuit (compilePositiveMCUCircuit circuit) =
      denotePositiveMCUCircuit circuit := by
  induction circuit with
  | nil => rfl
  | cons gate circuit ih =>
      change denoteU2Circuit
          (compilePositiveMCU gate ++ compilePositiveMCUCircuit circuit) =
        denotePositiveMCUCircuit circuit * denotePositiveMCU gate
      rw [denoteU2Circuit_append, ih, compilePositiveMCU_correct]

/-- Compile an MCU with arbitrary positive and negative controls.

Negative controls are first normalized into a chronological positive-only
circuit, and every resulting gate is then compiled without ancillas.
-/
noncomputable def compileMCU {n : ℕ} (gate : MCU n) : U2Circuit n :=
  compilePositiveMCUCircuit (normalizeNegativeControls gate)

/-- Compiling one arbitrary-control MCU preserves its exact denotation. -/
theorem compileMCU_correct {n : ℕ} (gate : MCU n) :
    denoteU2Circuit (compileMCU gate) = denoteMCU gate := by
  rw [compileMCU, compilePositiveMCUCircuit_correct,
    normalizeNegativeControls_correct]

/-- Compile an entire chronological MCU circuit to `U(2)` gates and CNOTs. -/
noncomputable def compileMCUCircuit {n : ℕ} (circuit : MCUCircuit n) : U2Circuit n :=
  circuit.flatMap compileMCU

/-- Gatewise MCU compilation preserves chronological circuit denotation. -/
theorem compileMCUCircuit_correct {n : ℕ} (circuit : MCUCircuit n) :
    denoteU2Circuit (compileMCUCircuit circuit) = denoteMCUCircuit circuit := by
  induction circuit with
  | nil => rfl
  | cons gate circuit ih =>
      change denoteU2Circuit (compileMCU gate ++ compileMCUCircuit circuit) =
        denoteMCUCircuit circuit * denoteMCU gate
      rw [denoteU2Circuit_append, ih, compileMCU_correct]

end QuantumCircuit
