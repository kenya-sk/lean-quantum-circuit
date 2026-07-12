import QuantumCircuit.Circuit.Syntax
import QuantumCircuit.Circuit.Semantics

/-!
# Elimination of negative controls

A negative control is converted to a positive one by flipping its wire before
the controlled gate and flipping it back afterwards.  Lists remain
chronological throughout this module.
-/

namespace QuantumCircuit

/-! ## Basis flips -/

/-- Toggle one wire of a computational-basis state. -/
def toggleBasis {n : ℕ} (wire : Fin n) (x : Basis n) : Basis n :=
  (basisTargetEquiv wire).symm
    (boolFinEquiv (!(x wire)), (basisTargetEquiv wire x).2)

/-- Splitting a toggled state exposes the negated bit and unchanged rest. -/
@[simp]
theorem basisTargetEquiv_toggleBasis {n : ℕ} (wire : Fin n) (x : Basis n) :
    basisTargetEquiv wire (toggleBasis wire x) =
      (boolFinEquiv (!(x wire)), (basisTargetEquiv wire x).2) :=
  (basisTargetEquiv wire).apply_symm_apply _

/-- Toggling changes the selected wire to its Boolean negation. -/
@[simp]
theorem toggleBasis_apply_self {n : ℕ} (wire : Fin n) (x : Basis n) :
    toggleBasis wire x wire = !(x wire) := by
  apply boolFinEquiv.injective
  change (basisTargetEquiv wire (toggleBasis wire x)).1 =
    (boolFinEquiv (!(x wire)), (basisTargetEquiv wire x).2).1
  exact congrArg Prod.fst (basisTargetEquiv_toggleBasis wire x)

/-- Toggling one wire leaves every different wire unchanged. -/
@[simp]
theorem toggleBasis_apply_of_ne {n : ℕ} (wire other : Fin n)
    (h : other ≠ wire) (x : Basis n) :
    toggleBasis wire x other = x other := by
  have hrest := congrArg Prod.snd (basisTargetEquiv_toggleBasis wire x)
  exact congrFun hrest ⟨other, h⟩

/-- Toggling the same wire twice is the identity. -/
@[simp]
theorem toggleBasis_involutive {n : ℕ} (wire : Fin n) (x : Basis n) :
    toggleBasis wire (toggleBasis wire x) = x := by
  funext other
  by_cases h : other = wire
  · subst other
    simp
  · simp [toggleBasis_apply_of_ne wire other h]

/-- A wire toggle is injective. -/
theorem toggleBasis_injective {n : ℕ} (wire : Fin n) :
    Function.Injective (toggleBasis wire) := by
  intro x y hxy
  simpa only [toggleBasis_involutive] using congrArg (toggleBasis wire) hxy

/-- Interpret a chronological wire list as successive basis-state toggles. -/
def toggleWires {n : ℕ} : List (Fin n) → Basis n → Basis n
  | [], x => x
  | wire :: wires, x => toggleWires wires (toggleBasis wire x)

/-- The empty toggle list changes no basis state. -/
@[simp]
theorem toggleWires_nil {n : ℕ} (x : Basis n) :
    toggleWires ([] : List (Fin n)) x = x :=
  rfl

/-- A chronological toggle list executes its head first. -/
@[simp]
theorem toggleWires_cons {n : ℕ} (wire : Fin n) (wires : List (Fin n)) (x : Basis n) :
    toggleWires (wire :: wires) x = toggleWires wires (toggleBasis wire x) :=
  rfl

/-- Appending toggle lists executes the right list after the left list. -/
theorem toggleWires_append {n : ℕ} (left right : List (Fin n)) (x : Basis n) :
    toggleWires (left ++ right) x = toggleWires right (toggleWires left x) := by
  induction left generalizing x with
  | nil => rfl
  | cons wire wires ih => simp [ih]

/-- Reversing a toggle list gives the inverse basis transformation. -/
@[simp]
theorem toggleWires_reverse_cancel {n : ℕ} (wires : List (Fin n)) (x : Basis n) :
    toggleWires wires.reverse (toggleWires wires x) = x := by
  induction wires generalizing x with
  | nil => rfl
  | cons wire wires ih =>
      rw [List.reverse_cons, toggleWires_append]
      simp [ih]

/-- With no duplicate wires, `toggleWires` negates exactly the listed coordinates. -/
theorem toggleWires_apply_of_nodup {n : ℕ} (wires : List (Fin n))
    (hnodup : wires.Nodup) (x : Basis n) (wire : Fin n) :
    toggleWires wires x wire = if wire ∈ wires then !(x wire) else x wire := by
  induction wires generalizing x with
  | nil => simp
  | cons head tail ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hhead, htail⟩
      by_cases h : wire = head
      · subst wire
        simp [ih htail, hhead]
      · simp [ih htail, h]

/-! ## Semantics of X layers -/

/-- An empty-control positive MCU denotes an ordinary one-qubit gate. -/
@[simp]
theorem denotePositiveMCU_single {n : ℕ} (wire : Fin n) (block : U2) :
    denotePositiveMCU (PositiveMCU.single wire block) =
      targetBlockUnitary wire (fun _ => block) :=
  rfl

/-- Matrix entries of the positive empty-control X gate form a basis permutation. -/
@[simp]
theorem denotePositiveX_apply {n : ℕ} (wire : Fin n) (y x : Basis n) :
    denotePositiveMCU (PositiveMCU.single wire pauliX) y x =
      if y = toggleBasis wire x then 1 else 0 := by
  rw [denotePositiveMCU_single, targetBlockUnitary_apply]
  simp only [basisTargetEquiv_fst, pauliX_bool_apply]
  have heq :
      y = toggleBasis wire x ↔
        (basisTargetEquiv wire y).2 = (basisTargetEquiv wire x).2 ∧
          y wire = !(x wire) := by
    constructor
    · intro hxy
      subst y
      simp
    · rintro ⟨hrest, hwire⟩
      apply (basisTargetEquiv wire).injective
      apply Prod.ext
      · simp [hwire]
      · simpa using hrest
  by_cases hrest :
      (basisTargetEquiv wire y).2 = (basisTargetEquiv wire x).2
  · rw [if_pos hrest]
    simp [heq, hrest]
  · rw [if_neg hrest]
    simp [heq, hrest]

/-- An empty-control X gate permutes every amplitude by `toggleBasis`. -/
theorem denotePositiveX_mulVec {n : ℕ} (wire : Fin n)
    (v : Basis n → ℂ) (y : Basis n) :
    Matrix.mulVec
        (denotePositiveMCU (PositiveMCU.single wire pauliX) :
          Matrix (Basis n) (Basis n) ℂ)
        v y = v (toggleBasis wire y) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (toggleBasis wire y)]
  · rw [denotePositiveX_apply]
    simp
  · intro x _ hne
    have hy : y ≠ toggleBasis wire x := by
      intro hyx
      apply hne
      simpa using (congrArg (toggleBasis wire) hyx).symm
    rw [denotePositiveX_apply, if_neg hy]
    simp
  · simp

/-- A chronological circuit of empty-control X gates. -/
def positiveXLayer {n : ℕ} (wires : List (Fin n)) : PositiveMCUCircuit n :=
  wires.map fun wire => PositiveMCU.single wire pauliX

/-- An X layer acts on arbitrary amplitudes by the inverse (reversed) toggle list. -/
theorem denotePositiveXLayer_mulVec {n : ℕ} (wires : List (Fin n))
    (v : Basis n → ℂ) (y : Basis n) :
    Matrix.mulVec
        (denotePositiveMCUCircuit (positiveXLayer wires) :
          Matrix (Basis n) (Basis n) ℂ)
        v y = v (toggleWires wires.reverse y) := by
  induction wires generalizing v y with
  | nil => simp [positiveXLayer]
  | cons wire wires ih =>
      rw [positiveXLayer, List.map_cons, denotePositiveMCUCircuit_cons,
        show List.map (fun wire => PositiveMCU.single wire pauliX) wires =
          positiveXLayer wires by rfl]
      change Matrix.mulVec
        ((denotePositiveMCUCircuit (positiveXLayer wires) :
            Matrix (Basis n) (Basis n) ℂ) *
          (denotePositiveMCU (PositiveMCU.single wire pauliX) :
            Matrix (Basis n) (Basis n) ℂ)) v y = _
      rw [← Matrix.mulVec_mulVec]
      rw [ih, denotePositiveX_mulVec]
      simp only [List.reverse_cons, toggleWires_append, toggleWires_cons, toggleWires_nil]

/-- An X layer sends a basis ket to the successively toggled basis ket. -/
theorem denotePositiveXLayer_mulVec_ket {n : ℕ} (wires : List (Fin n)) (x : Basis n) :
    Matrix.mulVec
        (denotePositiveMCUCircuit (positiveXLayer wires) :
          Matrix (Basis n) (Basis n) ℂ)
        (ket x) = ket (toggleWires wires x) := by
  funext y
  rw [denotePositiveXLayer_mulVec]
  simp only [ket, Pi.single_apply]
  have heq :
      toggleWires wires.reverse y = x ↔ y = toggleWires wires x := by
    constructor
    · intro h
      have hc := toggleWires_reverse_cancel wires.reverse y
      simpa [h] using hc.symm
    · intro h
      rw [h, toggleWires_reverse_cancel]
  simp [heq]

/-! ## Negative-wire extraction and normalized syntax -/

namespace MCU

/-- Control wires whose literals expect `false`, in their original chronological order. -/
def negativeControlWires {n : ℕ} (gate : MCU n) : List (Fin n) :=
  gate.controls.filterMap fun literal =>
    if literal.expected then none else some literal.wire

/-- The wires selected by `negativeControlWires` are exactly the negative literals. -/
theorem mem_negativeControlWires_iff {n : ℕ} (gate : MCU n) (wire : Fin n) :
    wire ∈ gate.negativeControlWires ↔
      ∃ literal ∈ gate.controls, literal.wire = wire ∧ literal.expected = false := by
  simp only [negativeControlWires, List.mem_filterMap]
  constructor
  · rintro ⟨literal, hmem, hif⟩
    cases hexpected : literal.expected <;> simp [hexpected] at hif
    exact ⟨literal, hmem, hif, hexpected⟩
  · rintro ⟨literal, hmem, rfl, hexpected⟩
    exact ⟨literal, hmem, by simp [hexpected]⟩

private theorem negativeControlWires_nodup_aux {n : ℕ} :
    ∀ controls : List (ControlLiteral n),
      (controls.map ControlLiteral.wire).Nodup →
        (controls.filterMap fun literal =>
          if literal.expected then none else some literal.wire).Nodup
  | [], _ => by simp
  | literal :: controls, hnodup => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, htail⟩
      cases hexpected : literal.expected
      · simp only [List.filterMap_cons, hexpected, Bool.false_eq_true, ↓reduceIte,
          List.nodup_cons]
        constructor
        · intro hmem
          apply hnotmem
          rcases List.mem_filterMap.mp hmem with ⟨literal', hliteral', hif⟩
          cases hexpected' : literal'.expected <;> simp [hexpected'] at hif
          exact List.mem_map.mpr ⟨literal', hliteral', hif⟩
        · exact negativeControlWires_nodup_aux controls htail
      · simp only [List.filterMap_cons, hexpected, ↓reduceIte]
        exact negativeControlWires_nodup_aux controls htail

/-- Negative control wires are pairwise distinct. -/
theorem negativeControlWires_nodup {n : ℕ} (gate : MCU n) :
    gate.negativeControlWires.Nodup :=
  negativeControlWires_nodup_aux gate.controls gate.controls_nodup

/-- A literal's wire is selected for flipping exactly when that literal is negative. -/
theorem literal_wire_mem_negativeControlWires_iff {n : ℕ} (gate : MCU n)
    (literal : ControlLiteral n) (hmem : literal ∈ gate.controls) :
    literal.wire ∈ gate.negativeControlWires ↔ literal.expected = false := by
  constructor
  · intro hnegative
    rcases (gate.mem_negativeControlWires_iff literal.wire).mp hnegative with
      ⟨other, hother, hwire, hexpected⟩
    have heq : other = literal :=
      List.inj_on_of_nodup_map gate.controls_nodup hother hmem hwire
    simpa [heq] using hexpected
  · intro hexpected
    exact (gate.mem_negativeControlWires_iff literal.wire).mpr
      ⟨literal, hmem, rfl, hexpected⟩

/-- Flipping all negative controls preserves the MCU target wire. -/
@[simp]
theorem toggleNegativeControls_target {n : ℕ} (gate : MCU n) (x : Basis n) :
    toggleWires gate.negativeControlWires x gate.target = x gate.target := by
  have hnotmem : gate.target ∉ gate.negativeControlWires := by
    intro hmem
    rcases (gate.mem_negativeControlWires_iff gate.target).mp hmem with
      ⟨literal, hliteral, hwire, _⟩
    apply gate.target_not_control
    exact List.mem_map.mpr ⟨literal, hliteral, hwire⟩
  rw [toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup]
  simp [hnotmem]

/-- Rest-coordinate equality is invariant under flipping the negative-control wires. -/
theorem toggleNegativeControls_rest_eq_iff {n : ℕ} (gate : MCU n) (x y : Basis n) :
    (basisTargetEquiv gate.target (toggleWires gate.negativeControlWires x)).2 =
        (basisTargetEquiv gate.target (toggleWires gate.negativeControlWires y)).2 ↔
      (basisTargetEquiv gate.target x).2 = (basisTargetEquiv gate.target y).2 := by
  constructor
  · intro hrest
    funext wire
    have hvalue := congrFun hrest wire
    change toggleWires gate.negativeControlWires x wire.1 =
      toggleWires gate.negativeControlWires y wire.1 at hvalue
    rw [toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup,
      toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup] at hvalue
    by_cases hmem : wire.1 ∈ gate.negativeControlWires
    · simp [hmem] at hvalue
      exact hvalue
    · simpa [hmem] using hvalue
  · intro hrest
    funext wire
    have hvalue := congrFun hrest wire
    change x wire.1 = y wire.1 at hvalue
    change toggleWires gate.negativeControlWires x wire.1 =
      toggleWires gate.negativeControlWires y wire.1
    rw [toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup,
      toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup]
    by_cases hmem : wire.1 ∈ gate.negativeControlWires <;> simp [hmem, hvalue]

/-- After negative wires are flipped, requiring every control to be `true` is
equivalent to the original mixed positive/negative control predicate. -/
theorem toggleNegativeControls_literal_iff {n : ℕ} (gate : MCU n)
    (literal : ControlLiteral n) (hmem : literal ∈ gate.controls) (x : Basis n) :
    toggleWires gate.negativeControlWires x literal.wire = true ↔
      x literal.wire = literal.expected := by
  rw [toggleWires_apply_of_nodup _ gate.negativeControlWires_nodup]
  cases hexpected : literal.expected <;>
    simp [gate.literal_wire_mem_negativeControlWires_iff literal hmem, hexpected]

end MCU

/-- The positive empty-control Pauli-X gate used to flip one control wire. -/
def positiveX {n : ℕ} (wire : Fin n) : PositiveMCU n :=
  PositiveMCU.single wire pauliX

/-- The chronological layer of X gates placed before a normalized MCU. -/
def negativeControlFlips {n : ℕ} (gate : MCU n) : PositiveMCUCircuit n :=
  positiveXLayer gate.negativeControlWires

/-- The central gate obtained by changing every control literal to positive. -/
def positiveCore {n : ℕ} (gate : MCU n) : PositiveMCU n where
  controls := gate.controls.map ControlLiteral.wire
  controls_nodup := gate.controls_nodup
  target := gate.target
  target_not_control := gate.target_not_control
  block := gate.block

/-- The positive core has exactly the original control wires. -/
@[simp]
theorem positiveCore_controls {n : ℕ} (gate : MCU n) :
    (positiveCore gate).controls = gate.controls.map ControlLiteral.wire :=
  rfl

/-- The positive core preserves the original target. -/
@[simp]
theorem positiveCore_target {n : ℕ} (gate : MCU n) :
    (positiveCore gate).target = gate.target :=
  rfl

/-- The positive core preserves the original one-qubit block. -/
@[simp]
theorem positiveCore_block {n : ℕ} (gate : MCU n) :
    (positiveCore gate).block = gate.block :=
  rfl

/-- The underlying MCU of the positive core uses positive versions of all original literals. -/
@[simp]
theorem positiveCore_toMCU_controls {n : ℕ} (gate : MCU n) :
    (positiveCore gate).toMCU.controls =
      gate.controls.map (fun literal => ControlLiteral.positive literal.wire) := by
  simp [positiveCore, List.map_map, Function.comp_def]

/-- The positive core is enabled on a flipped state exactly when the original MCU is enabled. -/
theorem positiveCore_controlsSatisfied_toggle {n : ℕ} (gate : MCU n) (x : Basis n) :
    (positiveCore gate).toMCU.controlsSatisfied
        (basisTargetEquiv gate.target (toggleWires gate.negativeControlWires x)).2 =
      gate.controlsSatisfied (basisTargetEquiv gate.target x).2 := by
  change (positiveCore gate).toMCU.controlsSatisfied
      (basisTargetEquiv (positiveCore gate).toMCU.target
        (toggleWires gate.negativeControlWires x)).2 =
    gate.controlsSatisfied (basisTargetEquiv gate.target x).2
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hs
    have hs' := (MCU.controlsSatisfied_basis_iff (positiveCore gate).toMCU
      (toggleWires gate.negativeControlWires x)).mp hs
    apply (MCU.controlsSatisfied_basis_iff gate x).mpr
    intro literal hmem
    have hpositive : ControlLiteral.positive literal.wire ∈
        (positiveCore gate).toMCU.controls := by
      rw [positiveCore_toMCU_controls]
      exact List.mem_map.mpr ⟨literal, hmem, rfl⟩
    exact (gate.toggleNegativeControls_literal_iff literal hmem x).mp
      (hs' _ hpositive)
  · intro hs
    have hs' := (MCU.controlsSatisfied_basis_iff gate x).mp hs
    apply (MCU.controlsSatisfied_basis_iff (positiveCore gate).toMCU
      (toggleWires gate.negativeControlWires x)).mpr
    intro literal hmem
    rw [positiveCore_toMCU_controls] at hmem
    rcases List.mem_map.mp hmem with ⟨original, horiginal, heq⟩
    subst literal
    exact (gate.toggleNegativeControls_literal_iff original horiginal x).mpr
      (hs' original horiginal)

/-- Normalize one MCU.

In chronological order this is: X on every negative-control wire, the central
positive-controlled gate, then the same X gates in reverse order.
-/
def normalizeNegativeControls {n : ℕ} (gate : MCU n) : PositiveMCUCircuit n :=
  let flips := negativeControlFlips gate
  flips ++ [positiveCore gate] ++ flips.reverse

/-- The defining chronological decomposition of negative-control normalization. -/
theorem normalizeNegativeControls_eq {n : ℕ} (gate : MCU n) :
    normalizeNegativeControls gate =
      negativeControlFlips gate ++ [positiveCore gate] ++
        (negativeControlFlips gate).reverse :=
  rfl

/-- Reversing an X layer is the X layer of the reversed wire list. -/
theorem positiveXLayer_reverse {n : ℕ} (wires : List (Fin n)) :
    (positiveXLayer wires).reverse = positiveXLayer wires.reverse := by
  simp [positiveXLayer]

/-- Matrix order induced by the chronological normalization list.

The pre-layer is rightmost, the central gate acts next, and the reversed
post-layer is leftmost.
-/
theorem denote_normalizeNegativeControls_order {n : ℕ} (gate : MCU n) :
    denotePositiveMCUCircuit (normalizeNegativeControls gate) =
      denotePositiveMCUCircuit (positiveXLayer gate.negativeControlWires.reverse) *
        (denotePositiveMCU (positiveCore gate) *
          denotePositiveMCUCircuit (positiveXLayer gate.negativeControlWires)) := by
  rw [normalizeNegativeControls_eq, negativeControlFlips, positiveXLayer_reverse,
    denotePositiveMCUCircuit_append, denotePositiveMCUCircuit_append]
  simp

/-- Pointwise action of a normalized MCU on a computational-basis ket. -/
theorem normalizeNegativeControls_mulVec_ket_apply {n : ℕ} (gate : MCU n)
    (x y : Basis n) :
    Matrix.mulVec
        (denotePositiveMCUCircuit (normalizeNegativeControls gate) :
          Matrix (Basis n) (Basis n) ℂ)
        (ket x) y =
      Matrix.mulVec
        (denotePositiveMCU (positiveCore gate) : Matrix (Basis n) (Basis n) ℂ)
        (ket (toggleWires gate.negativeControlWires x))
        (toggleWires gate.negativeControlWires y) := by
  rw [denote_normalizeNegativeControls_order]
  change Matrix.mulVec
    ((denotePositiveMCUCircuit (positiveXLayer gate.negativeControlWires.reverse) :
        Matrix (Basis n) (Basis n) ℂ) *
      ((denotePositiveMCU (positiveCore gate) : Matrix (Basis n) (Basis n) ℂ) *
        (denotePositiveMCUCircuit (positiveXLayer gate.negativeControlWires) :
          Matrix (Basis n) (Basis n) ℂ))) (ket x) y = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    denotePositiveXLayer_mulVec_ket, denotePositiveXLayer_mulVec]
  simp

/-- The positive core on flipped coordinates has the original MCU's basis action. -/
theorem positiveCore_flipped_action {n : ℕ} (gate : MCU n) (x y : Basis n) :
    Matrix.mulVec
        (denotePositiveMCU (positiveCore gate) : Matrix (Basis n) (Basis n) ℂ)
        (ket (toggleWires gate.negativeControlWires x))
        (toggleWires gate.negativeControlWires y) =
      Matrix.mulVec (denoteMCU gate : Matrix (Basis n) (Basis n) ℂ) (ket x) y := by
  rw [denotePositiveMCU_eq_denoteMCU, denoteMCU_mulVec_ket, denoteMCU_mulVec_ket]
  simp only [PositiveMCU.toMCU_target, positiveCore_target,
    PositiveMCU.toMCU_block, positiveCore_block]
  change
    (if
        (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires y)).2 =
          (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires x)).2 then
      (if
          (positiveCore gate).toMCU.controlsSatisfied
              (basisTargetEquiv (positiveCore gate).toMCU.target
                (toggleWires gate.negativeControlWires y)).2 then
        gate.block else 1)
        (boolFinEquiv
          (toggleWires gate.negativeControlWires y (positiveCore gate).toMCU.target))
        (boolFinEquiv
          (toggleWires gate.negativeControlWires x (positiveCore gate).toMCU.target))
    else 0) =
    if (basisTargetEquiv gate.target y).2 = (basisTargetEquiv gate.target x).2 then
      (if gate.controlsSatisfied (basisTargetEquiv gate.target y).2 then gate.block else 1)
        (boolFinEquiv (y gate.target)) (boolFinEquiv (x gate.target))
    else 0
  have hrest := gate.toggleNegativeControls_rest_eq_iff y x
  by_cases h : (basisTargetEquiv gate.target y).2 = (basisTargetEquiv gate.target x).2
  · have hflippedGate := hrest.mpr h
    have hflipped :
        (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires y)).2 =
          (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires x)).2 :=
      hflippedGate
    have hsatisfied :
        (positiveCore gate).toMCU.controlsSatisfied
            (basisTargetEquiv (positiveCore gate).toMCU.target
              (toggleWires gate.negativeControlWires y)).2 =
          gate.controlsSatisfied (basisTargetEquiv gate.target y).2 :=
      positiveCore_controlsSatisfied_toggle gate y
    have htargetY :
        toggleWires gate.negativeControlWires y (positiveCore gate).toMCU.target =
          y gate.target :=
      gate.toggleNegativeControls_target y
    have htargetX :
        toggleWires gate.negativeControlWires x (positiveCore gate).toMCU.target =
          x gate.target :=
      gate.toggleNegativeControls_target x
    rw [if_pos hflipped, if_pos h, hsatisfied, htargetY, htargetX]
  · have hflipped : ¬
        (basisTargetEquiv gate.target (toggleWires gate.negativeControlWires y)).2 =
          (basisTargetEquiv gate.target (toggleWires gate.negativeControlWires x)).2 :=
      fun h' => h (hrest.mp h')
    have hflippedCore : ¬
        (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires y)).2 =
          (basisTargetEquiv (positiveCore gate).toMCU.target
            (toggleWires gate.negativeControlWires x)).2 :=
      hflipped
    rw [if_neg hflippedCore, if_neg h]

/-- Normalizing one MCU preserves its exact unitary denotation. -/
theorem normalizeNegativeControls_correct {n : ℕ} (gate : MCU n) :
    denotePositiveMCUCircuit (normalizeNegativeControls gate) = denoteMCU gate := by
  apply Subtype.ext
  apply matrix_eq_of_basis_action_eq
  intro x
  funext y
  rw [normalizeNegativeControls_mulVec_ket_apply]
  exact positiveCore_flipped_action gate x y

/-- Normalize every gate of an MCU circuit, preserving chronological order. -/
def normalizeNegativeControlsCircuit {n : ℕ}
    (circuit : MCUCircuit n) : PositiveMCUCircuit n :=
  circuit.flatMap normalizeNegativeControls

/-- Normalizing every MCU in a chronological circuit preserves exact denotation. -/
theorem normalizeNegativeControlsCircuit_correct {n : ℕ} (circuit : MCUCircuit n) :
    denotePositiveMCUCircuit (normalizeNegativeControlsCircuit circuit) =
      denoteMCUCircuit circuit := by
  induction circuit with
  | nil => rfl
  | cons gate circuit ih =>
      change denotePositiveMCUCircuit
          (normalizeNegativeControls gate ++ normalizeNegativeControlsCircuit circuit) =
        denoteMCUCircuit circuit * denoteMCU gate
      rw [denotePositiveMCUCircuit_append, ih, normalizeNegativeControls_correct]

/-- A concrete one-negative-control Pauli-X normalization example. -/
theorem normalizeNegativeControlX_example :
    let gate : MCU 2 := MCU.controlled 0 1 (by decide) false pauliX
    denotePositiveMCUCircuit (normalizeNegativeControls gate) = denoteMCU gate := by
  exact normalizeNegativeControls_correct _

end QuantumCircuit
