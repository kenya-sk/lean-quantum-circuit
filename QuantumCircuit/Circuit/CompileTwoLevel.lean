import QuantumCircuit.Matrix.ReindexBasis
import QuantumCircuit.Circuit.GrayPath
import QuantumCircuit.Circuit.Semantics

/-!
# Compiling two-level gates to multi-controlled unitaries

The compiler follows the recursive construction of `grayPath`.  At each
nonfinal step, a fully controlled Pauli `X` exchanges two consecutive path
vertices.  The same exchange is emitted again after the recursive circuit,
so the chronological order is `P ++ center ++ P.reverse`.
-/

namespace QuantumCircuit

/-! ## Fully controlled target gates -/

/-- One control literal for every wire except `target`, matching `state`. -/
private noncomputable def restControls {n : ℕ} (state : Basis n) (target : Fin n) :
    List (ControlLiteral n) :=
  ((Finset.univ.erase target).toList.map fun wire =>
    ({ wire := wire, expected := state wire } : ControlLiteral n))

private theorem restControls_wires {n : ℕ} (state : Basis n) (target : Fin n) :
    (restControls state target).map ControlLiteral.wire =
      (Finset.univ.erase target).toList := by
  simp [restControls, List.map_map, Function.comp_def]

private theorem mem_restControls_iff {n : ℕ} (state : Basis n) (target : Fin n)
    (literal : ControlLiteral n) :
    literal ∈ restControls state target ↔
      literal.wire ≠ target ∧ literal.expected = state literal.wire := by
  simp only [restControls, List.mem_map, Finset.mem_toList, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨wire, hwire, rfl⟩
    exact ⟨hwire, rfl⟩
  · rintro ⟨hwire, hexpected⟩
    refine ⟨literal.wire, hwire, ?_⟩
    apply ControlLiteral.ext
    · rfl
    · simpa using hexpected.symm

/-- An MCU controlled on the complete assignment away from its target. -/
private noncomputable def fullyControlled {n : ℕ} (state : Basis n) (target : Fin n)
    (block : U2) : MCU n where
  controls := restControls state target
  controls_nodup := by
    rw [restControls_wires]
    exact Finset.nodup_toList _
  target := target
  target_not_control := by
    rw [restControls_wires]
    simp
  block := block

@[simp] private theorem fullyControlled_target {n : ℕ} (state : Basis n)
    (target : Fin n) (block : U2) :
    (fullyControlled state target block).target = target :=
  rfl

@[simp] private theorem fullyControlled_block {n : ℕ} (state : Basis n)
    (target : Fin n) (block : U2) :
    (fullyControlled state target block).block = block :=
  rfl

private theorem fullyControlled_satisfied_iff {n : ℕ} (state z : Basis n)
    (target : Fin n) (block : U2) :
    (fullyControlled state target block).controlsSatisfied
          (basisTargetEquiv target z).2 = true ↔
      ∀ wire, wire ≠ target → z wire = state wire := by
  simp only [fullyControlled]
  rw [MCU.controlsSatisfied_basis_iff]
  constructor
  · intro h wire hwire
    exact h { wire := wire, expected := state wire }
      ((mem_restControls_iff state target _).2 ⟨hwire, rfl⟩)
  · intro h literal hliteral
    have hl := (mem_restControls_iff state target literal).1 hliteral
    rw [hl.2]
    exact h literal.wire hl.1

private theorem targetRest_eq_iff {n : ℕ} (state z : Basis n)
    (target : Fin n) :
    (basisTargetEquiv target z).2 = (basisTargetEquiv target state).2 ↔
      ∀ wire, wire ≠ target → z wire = state wire := by
  constructor
  · intro h wire hwire
    exact congrFun h ⟨wire, hwire⟩
  · intro h
    funext wire
    exact h wire.1 wire.2

private theorem fullyControlled_satisfied_iff_rest {n : ℕ} (state z : Basis n)
    (target : Fin n) (block : U2) :
    (fullyControlled state target block).controlsSatisfied
          (basisTargetEquiv target z).2 = true ↔
      (basisTargetEquiv target z).2 =
        (basisTargetEquiv target state).2 := by
  rw [fullyControlled_satisfied_iff, targetRest_eq_iff]

private theorem fullyControlled_satisfied_rest_iff {n : ℕ} (state : Basis n)
    (target : Fin n) (block : U2) (rest : TargetRest n target) :
    (fullyControlled state target block).controlsSatisfied rest = true ↔
      rest = (basisTargetEquiv target state).2 := by
  simp only [fullyControlled]
  rw [MCU.controlsSatisfied_eq_true_iff]
  constructor
  · intro h
    funext wire
    have hw := h { wire := wire.1, expected := state wire.1 }
      ((mem_restControls_iff state target _).2 ⟨wire.2, rfl⟩)
    simpa [targetRestValue, wire.2] using hw
  · intro h literal hliteral
    subst rest
    have hl := (mem_restControls_iff state target literal).1 hliteral
    rw [hl.2]
    simp [targetRestValue, hl.1]

private theorem denote_fullyControlled {n : ℕ} (state : Basis n)
    (target : Fin n) (block : U2) :
    denoteMCU (fullyControlled state target block) =
      targetBlockUnitary target (fun rest =>
        if rest = (basisTargetEquiv target state).2 then block else 1) := by
  unfold denoteMCU
  simp only [fullyControlled_target, fullyControlled_block]
  apply congrArg (targetBlockUnitary target)
  funext rest
  by_cases hs : (fullyControlled state target block).controlsSatisfied rest = true
  · have hrest :=
      (fullyControlled_satisfied_rest_iff state target block rest).1 hs
    rw [if_pos hs, if_pos hrest]
  · have hrest : rest ≠ (basisTargetEquiv target state).2 := fun h =>
      hs ((fullyControlled_satisfied_rest_iff state target block rest).2 h)
    rw [if_neg hs, if_neg hrest]

private theorem denote_fullyControlled_apply {n : ℕ} (state : Basis n)
    (target : Fin n) (block : U2) (z w : Basis n) :
    denoteMCU (fullyControlled state target block) z w =
      if (basisTargetEquiv target z).2 = (basisTargetEquiv target w).2 then
        (if (basisTargetEquiv target z).2 =
              (basisTargetEquiv target state).2 then block else 1)
          (boolFinEquiv (z target)) (boolFinEquiv (w target))
      else 0 := by
  rw [denote_fullyControlled, targetBlockUnitary_apply]
  simp only [basisTargetEquiv_fst]

/-! ## Entry formulas for two-level gates -/

/-- Complete entrywise formula, including the two off-block zero rectangles. -/
private theorem QubitTwoLevel.toUnitary_apply_full {n : ℕ}
    (g : QubitTwoLevel n) (z w : Basis n) :
    g.toUnitary z w =
      if z = g.x then
        if w = g.x then g.block 0 0
        else if w = g.y then g.block 0 1 else 0
      else if z = g.y then
        if w = g.x then g.block 1 0
        else if w = g.y then g.block 1 1 else 0
      else if z = w then 1 else 0 := by
  by_cases hzx : z = g.x
  · subst z
    by_cases hwx : w = g.x
    · subst w
      simp
    · by_cases hwy : w = g.y
      · subst w
        simp [hwx]
      · simp only [if_neg hwx, if_neg hwy]
        change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.x)
            (basisFinEquiv n w) = 0
        simp [QubitTwoLevel.toFinTwoLevel, TwoLevel.toUnitary,
          TwoLevel.sumUnitary, hwx, hwy]
        rw [TwoLevel.indexEquiv_symm_i]
        rfl
  · by_cases hzy : z = g.y
    · subst z
      simp only [if_neg hzx]
      by_cases hwx : w = g.x
      · subst w
        simp
      · by_cases hwy : w = g.y
        · subst w
          simp [hwx]
        · simp only [if_neg hwx, if_neg hwy]
          change g.toFinTwoLevel.toUnitary (basisFinEquiv n g.y)
              (basisFinEquiv n w) = 0
          simp [QubitTwoLevel.toFinTwoLevel, TwoLevel.toUnitary,
            TwoLevel.sumUnitary, hwx, hwy]
          rw [TwoLevel.indexEquiv_symm_j]
          rfl
    · simpa [hzx, hzy] using g.toUnitary_apply_outside z w hzx hzy

/-! ## Adjacent pairs and orientation -/

/-- Conjugate a block by `X` when the first active state has target bit `true`. -/
private def orientedBlock {n : ℕ} (state : Basis n) (target : Fin n)
    (block : U2) : U2 :=
  if state target then pauliX * block * pauliX else block

@[simp] private theorem xax_apply_zero_zero (block : U2) :
    (pauliX * block * pauliX) 0 0 = block 1 1 := by
  change (((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
    (block : Matrix (Fin 2) (Fin 2) ℂ) *
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ)) 0 0) = block 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem xax_apply_zero_one (block : U2) :
    (pauliX * block * pauliX) 0 1 = block 1 0 := by
  change (((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
    (block : Matrix (Fin 2) (Fin 2) ℂ) *
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ)) 0 1) = block 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem xax_apply_one_zero (block : U2) :
    (pauliX * block * pauliX) 1 0 = block 0 1 := by
  change (((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
    (block : Matrix (Fin 2) (Fin 2) ℂ) *
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ)) 1 0) = block 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem xax_apply_one_one (block : U2) :
    (pauliX * block * pauliX) 1 1 = block 0 0 := by
  change (((pauliX : Matrix (Fin 2) (Fin 2) ℂ) *
    (block : Matrix (Fin 2) (Fin 2) ℂ) *
    (pauliX : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) = block 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem targetRest_updateToward {n : ℕ} (x y : Basis n)
    (target : Fin n) :
    (basisTargetEquiv target (updateToward x y target)).2 =
      (basisTargetEquiv target x).2 := by
  funext wire
  exact updateToward_apply_of_ne x y target wire.1 wire.2

private theorem updateToward_ne {n : ℕ} (x y : Basis n) (target : Fin n)
    (htarget : x target ≠ y target) :
    x ≠ updateToward x y target := by
  intro h
  apply htarget
  calc
    x target = updateToward x y target target := congrFun h target
    _ = y target := updateToward_apply_self x y target

private theorem eq_left_or_eq_right_of_targetRest_eq {n : ℕ}
    (x y z : Basis n) (target : Fin n)
    (htarget : x target ≠ y target)
    (hrest : (basisTargetEquiv target x).2 =
      (basisTargetEquiv target y).2)
    (hz : (basisTargetEquiv target z).2 =
      (basisTargetEquiv target x).2) :
    z = x ∨ z = y := by
  by_cases hbit : z target = x target
  · left
    apply (basisTargetEquiv target).injective
    apply Prod.ext
    · simp [hbit]
    · exact hz
  · have hzy : z target = y target := by
      cases hx : x target <;> cases hy : y target <;>
        cases hzbit : z target <;> simp_all
    right
    apply (basisTargetEquiv target).injective
    apply Prod.ext
    · simp [hzy]
    · exact hz.trans hrest

private theorem targetIdentity_entry {n : ℕ} (target : Fin n)
    (z w : Basis n) :
    (if (basisTargetEquiv target z).2 = (basisTargetEquiv target w).2 then
        (1 : U2) (boolFinEquiv (z target)) (boolFinEquiv (w target))
      else 0) = if z = w then 1 else 0 := by
  by_cases hzw : z = w
  · subst w
    simp
  · by_cases hrest : (basisTargetEquiv target z).2 =
        (basisTargetEquiv target w).2
    · have hbit : boolFinEquiv (z target) ≠ boolFinEquiv (w target) := by
        intro h
        apply hzw
        apply (basisTargetEquiv target).injective
        exact Prod.ext h hrest
      simp [hzw, hrest, hbit]
    · simp [hzw, hrest]

/-- A fully controlled block realizes a two-level gate on an adjacent pair.

When the first state carries target bit `true`, the natural Boolean target
basis has the opposite order from the declared two-level pair, hence `XAX`.
-/
private theorem denote_orientedAdjacent {n : ℕ} (x y : Basis n)
    (hxy : x ≠ y) (target : Fin n)
    (htarget : x target ≠ y target)
    (hrest : (basisTargetEquiv target x).2 =
      (basisTargetEquiv target y).2) (block : U2) :
    denoteMCU (fullyControlled x target (orientedBlock x target block)) =
      ({ x := x, y := y, hxy := hxy, block := block } :
        QubitTwoLevel n).toUnitary := by
  apply Matrix.UnitaryGroup.ext
  intro z w
  rw [denote_fullyControlled_apply,
    QubitTwoLevel.toUnitary_apply_full]
  by_cases hzx : z = x
  · subst z
    by_cases hwx : w = x
    · subst w
      cases hx : x target <;> simp [orientedBlock, hx]
    · by_cases hwy : w = y
      · subst w
        cases hx : x target <;> cases hy : y target <;>
          simp_all [orientedBlock]
      · have hwrest : (basisTargetEquiv target w).2 ≠
            (basisTargetEquiv target x).2 := by
          intro hwrest
          rcases eq_left_or_eq_right_of_targetRest_eq x y w target
              htarget hrest hwrest with hw | hw
          · exact hwx hw
          · exact hwy hw
        simp [hwx, hwy, hwrest.symm]
  · by_cases hzy : z = y
    · subst z
      by_cases hwx : w = x
      · subst w
        cases hx : x target <;> cases hy : y target <;>
          simp_all [orientedBlock]
      · by_cases hwy : w = y
        · subst w
          cases hx : x target <;> cases hy : y target <;>
            simp_all [orientedBlock]
        · have hwrest : (basisTargetEquiv target w).2 ≠
              (basisTargetEquiv target x).2 := by
            intro hwrest
            rcases eq_left_or_eq_right_of_targetRest_eq x y w target
                htarget hrest hwrest with hw | hw
            · exact hwx hw
            · exact hwy hw
          have hywrest : (basisTargetEquiv target y).2 ≠
              (basisTargetEquiv target w).2 := by
            intro hyw
            exact hwrest (hyw.symm.trans hrest.symm)
          simp [hzx, hwx, hwy, hywrest]
    · have hzrest : (basisTargetEquiv target z).2 ≠
          (basisTargetEquiv target x).2 := by
        intro hzrest
        rcases eq_left_or_eq_right_of_targetRest_eq x y z target
            htarget hrest hzrest with hz | hz
        · exact hzx hz
        · exact hzy hz
      simp only [if_neg hzx, if_neg hzy, if_neg hzrest]
      exact targetIdentity_entry target z w

@[simp] private theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  apply Matrix.UnitaryGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem orientedBlock_pauliX {n : ℕ} (state : Basis n)
    (target : Fin n) : orientedBlock state target pauliX = pauliX := by
  cases h : state target <;> simp [orientedBlock, h]

/-- The fully controlled `X` for one Gray step is its adjacent transposition. -/
private theorem denote_updateSwap {n : ℕ} (x y : Basis n)
    (target : Fin n) (htarget : x target ≠ y target) :
    denoteMCU (fullyControlled x target pauliX) =
      ({
        x := x
        y := updateToward x y target
        hxy := updateToward_ne x y target htarget
        block := pauliX
      } : QubitTwoLevel n).toUnitary := by
  simpa only [orientedBlock_pauliX] using
    (denote_orientedAdjacent x (updateToward x y target)
      (updateToward_ne x y target htarget) target
      (by simpa using htarget)
      (targetRest_updateToward x y target).symm pauliX)

private theorem swapTwoLevel_apply {n : ℕ} (x y : Basis n) (hxy : x ≠ y)
    (z w : Basis n) :
    ({ x := x, y := y, hxy := hxy, block := pauliX } :
        QubitTwoLevel n).toUnitary z w =
      if w = Equiv.swap x y z then 1 else 0 := by
  rw [QubitTwoLevel.toUnitary_apply_full]
  by_cases hzx : z = x
  · subst z
    by_cases hwx : w = x
    · subst w
      simp [Equiv.swap_apply_left, hxy]
    · by_cases hwy : w = y
      · subst w
        simp [hwx, Equiv.swap_apply_left]
      · simp [hwx, hwy, Equiv.swap_apply_left]
  · by_cases hzy : z = y
    · subst z
      simp [hzx, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      simp [hzx, hzy, eq_comm]

private theorem swapTwoLevel_apply' {n : ℕ} (x y : Basis n) (hxy : x ≠ y)
    (z w : Basis n) :
    ({ x := x, y := y, hxy := hxy, block := pauliX } :
        QubitTwoLevel n).toUnitary z w =
      if z = Equiv.swap x y w then 1 else 0 := by
  rw [swapTwoLevel_apply]
  congr 1
  apply propext
  constructor
  · intro h
    calc
      z = Equiv.swap x y (Equiv.swap x y z) :=
        (Equiv.swap_apply_self x y z).symm
      _ = Equiv.swap x y w := congrArg (Equiv.swap x y) h.symm
  · intro h
    calc
      w = Equiv.swap x y (Equiv.swap x y w) :=
        (Equiv.swap_apply_self x y w).symm
      _ = Equiv.swap x y z := congrArg (Equiv.swap x y) h.symm

private theorem swapTwoLevel_mul_left_apply {n : ℕ}
    (x y : Basis n) (hxy : x ≠ y) (matrix : UMat (Basis n))
    (z w : Basis n) :
    (({ x := x, y := y, hxy := hxy, block := pauliX } :
          QubitTwoLevel n).toUnitary * matrix) z w =
      matrix (Equiv.swap x y z) w := by
  simp [Matrix.mul_apply, swapTwoLevel_apply]

private theorem swapTwoLevel_mul_right_apply {n : ℕ}
    (x y : Basis n) (hxy : x ≠ y) (matrix : UMat (Basis n))
    (z w : Basis n) :
    (matrix * ({ x := x, y := y, hxy := hxy, block := pauliX } :
          QubitTwoLevel n).toUnitary) z w =
      matrix z (Equiv.swap x y w) := by
  simp [Matrix.mul_apply, swapTwoLevel_apply']

/-- Conjugating a two-level gate by an adjacent transposition moves its first
active coordinate and leaves the second active coordinate fixed. -/
private theorem conjugateTwoLevelBySwap {n : ℕ}
    (x middle y : Basis n) (hxm : x ≠ middle) (hmy : middle ≠ y)
    (hxy : x ≠ y) (block : U2) :
    (({ x := x, y := middle, hxy := hxm, block := pauliX } :
          QubitTwoLevel n).toUnitary *
        ({ x := middle, y := y, hxy := hmy, block := block } :
          QubitTwoLevel n).toUnitary) *
      ({ x := x, y := middle, hxy := hxm, block := pauliX } :
          QubitTwoLevel n).toUnitary =
    ({ x := x, y := y, hxy := hxy, block := block } :
      QubitTwoLevel n).toUnitary := by
  apply Matrix.UnitaryGroup.ext
  intro z w
  rw [swapTwoLevel_mul_right_apply, swapTwoLevel_mul_left_apply,
    QubitTwoLevel.toUnitary_apply_full,
    QubitTwoLevel.toUnitary_apply_full]
  have hyx : y ≠ x := hxy.symm
  have hym : y ≠ middle := hmy.symm
  have hmx : middle ≠ x := hxm.symm
  by_cases hzx : z = x <;> by_cases hzm : z = middle <;>
    by_cases hzy : z = y <;> by_cases hwx : w = x <;>
    by_cases hwm : w = middle <;> by_cases hwy : w = y <;>
    (set_option maxRecDepth 2000 in
      simp_all [Equiv.swap_apply_def])
  have hxw : x ≠ w := fun h => hwx h.symm
  have hmw : middle ≠ w := fun h => hwm h.symm
  simp [hxw, hmw]

/-! ## Gray-path compiler -/

/-- Recursive Gray-path implementation of one two-level gate.

At a nonfinal path edge the adjacent swap is emitted both before and after
the recursive circuit.  Thus the generated chronological list has the form
`P ++ [center] ++ P.reverse`.
-/
private noncomputable def compileGrayAux {n : ℕ} (x y : Basis n)
    (hxy : x ≠ y) (block : U2) : MCUCircuit n :=
  let target := differingWire x y hxy
  let next := updateToward x y target
  if hlast : next = y then
    [fullyControlled x target (orientedBlock x target block)]
  else
    let swap := fullyControlled x target pauliX
    swap :: (compileGrayAux next y hlast block ++ [swap])
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt x y (differingWire x y hxy)
    (differingWire_spec x y hxy)

private theorem compileGrayAux_correct {n : ℕ} (x y : Basis n)
    (hxy : x ≠ y) (block : U2) :
    denoteMCUCircuit (compileGrayAux x y hxy block) =
      ({ x := x, y := y, hxy := hxy, block := block } :
        QubitTwoLevel n).toUnitary := by
  rw [compileGrayAux]
  dsimp only
  split
  next hlast =>
    let target := differingWire x y hxy
    have htarget : x target ≠ y target := differingWire_spec x y hxy
    have hrest : (basisTargetEquiv target x).2 =
        (basisTargetEquiv target y).2 := by
      rw [← hlast]
      exact (targetRest_updateToward x y target).symm
    simp only [denoteMCUCircuit_cons, denoteMCUCircuit_nil, one_mul]
    exact denote_orientedAdjacent x y hxy target htarget hrest block
  next hlast =>
    let target := differingWire x y hxy
    let next := updateToward x y target
    let swap := fullyControlled x target pauliX
    have htarget : x target ≠ y target := differingWire_spec x y hxy
    have hxnext : x ≠ next := updateToward_ne x y target htarget
    rw [denoteMCUCircuit_cons, denoteMCUCircuit_append]
    simp only [denoteMCUCircuit_cons, denoteMCUCircuit_nil, one_mul]
    rw [compileGrayAux_correct next y hlast block]
    have hswap : denoteMCU swap =
        ({ x := x, y := next, hxy := hxnext, block := pauliX } :
          QubitTwoLevel n).toUnitary := by
      exact denote_updateSwap x y target htarget
    rw [hswap]
    exact conjugateTwoLevelBySwap x next y hxnext hlast hxy block
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt x y (differingWire x y hxy)
    (differingWire_spec x y hxy)

/-- Compile a computational-basis two-level gate to a chronological MCU
circuit using its Gray path. -/
noncomputable def compileQubitTwoLevelToMCU {n : ℕ}
    (gate : QubitTwoLevel n) : MCUCircuit n :=
  compileGrayAux gate.x gate.y gate.hxy gate.block

/-- A two-level gate whose active states have Hamming distance one compiles to
exactly one fully controlled MCU. -/
theorem compileQubitTwoLevelToMCU_length_of_hammingDist_eq_one {n : ℕ}
    (gate : QubitTwoLevel n) (hdist : hammingDist gate.x gate.y = 1) :
    (compileQubitTwoLevelToMCU gate).length = 1 := by
  let target := differingWire gate.x gate.y gate.hxy
  have htarget : gate.x target ≠ gate.y target :=
    differingWire_spec gate.x gate.y gate.hxy
  have hdecrease := hammingDist_updateToward_add_one
    gate.x gate.y target htarget
  have hzero : hammingDist (updateToward gate.x gate.y target) gate.y = 0 := by
    omega
  have hlast : updateToward gate.x gate.y target = gate.y :=
    hammingDist_eq_zero.mp hzero
  rw [compileQubitTwoLevelToMCU, compileGrayAux]
  simp [target, hlast]

/-- The Gray-path MCU compiler exactly preserves the two-level unitary. -/
theorem compileQubitTwoLevelToMCU_correct {n : ℕ}
    (gate : QubitTwoLevel n) :
    denoteMCUCircuit (compileQubitTwoLevelToMCU gate) = gate.toUnitary := by
  simpa [compileQubitTwoLevelToMCU] using
    compileGrayAux_correct gate.x gate.y gate.hxy gate.block

/-- Compile a chronological list of two-level gates and flatten the resulting
chronological MCU subcircuits. -/
noncomputable def compileTwoLevelListToMCU {n : ℕ}
    (gates : List (QubitTwoLevel n)) : MCUCircuit n :=
  gates.flatMap compileQubitTwoLevelToMCU

/-- Flat-mapping the one-gate compiler preserves chronological denotation. -/
theorem compileTwoLevelListToMCU_correct {n : ℕ}
    (gates : List (QubitTwoLevel n)) :
    denoteMCUCircuit (compileTwoLevelListToMCU gates) =
      denoteQubitTwoLevelList gates := by
  induction gates with
  | nil => simp [compileTwoLevelListToMCU]
  | cons gate gates ih =>
      rw [compileTwoLevelListToMCU, List.flatMap_cons,
        denoteMCUCircuit_append, compileQubitTwoLevelToMCU_correct]
      change denoteMCUCircuit (compileTwoLevelListToMCU gates) *
          gate.toUnitary = denoteQubitTwoLevelList gates * gate.toUnitary
      rw [ih]

end QuantumCircuit
