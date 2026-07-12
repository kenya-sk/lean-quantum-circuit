import QuantumCircuit.Circuit.Basis
import Mathlib.InformationTheory.Hamming

/-!
# Gray paths on the computational basis

The implementation changes one differing wire at a time.  Its recursion is
measured by Hamming distance to the destination.
-/

namespace QuantumCircuit

/-- Change wire `q` of `x` to its value in `y`. -/
def updateToward {n : ℕ} (x y : Basis n) (q : Fin n) : Basis n :=
  Function.update x q (y q)

/-- The selected coordinate has its destination value after an update. -/
@[simp]
theorem updateToward_apply_self {n : ℕ} (x y : Basis n) (q : Fin n) :
    updateToward x y q q = y q := by
  simp [updateToward]

/-- Every unselected coordinate is unchanged by an update. -/
@[simp]
theorem updateToward_apply_of_ne {n : ℕ} (x y : Basis n) (q r : Fin n)
    (h : r ≠ q) : updateToward x y q r = x r := by
  simp [updateToward, h]

/-- Updating a genuinely differing coordinate decreases Hamming distance by one. -/
theorem hammingDist_updateToward_add_one {n : ℕ} (x y : Basis n) (q : Fin n)
    (hq : x q ≠ y q) :
    hammingDist (updateToward x y q) y + 1 = hammingDist x y := by
  unfold hammingDist
  let differing : Finset (Fin n) := Finset.univ.filter fun r => x r ≠ y r
  change (Finset.univ.filter fun r => updateToward x y q r ≠ y r).card + 1 =
    differing.card
  have hqmem : q ∈ differing := by simp [differing, hq]
  have hfilter :
      Finset.univ.filter (fun r => updateToward x y q r ≠ y r) =
        differing.erase q := by
    ext r
    by_cases hr : r = q
    · subst r
      simp [differing]
    · simp [differing, updateToward, hr]
  rw [hfilter]
  exact Finset.card_erase_add_one hqmem

/-- Updating a differing coordinate strictly decreases distance to the destination. -/
theorem hammingDist_updateToward_lt {n : ℕ} (x y : Basis n) (q : Fin n)
    (hq : x q ≠ y q) :
    hammingDist (updateToward x y q) y < hammingDist x y := by
  have h := hammingDist_updateToward_add_one x y q hq
  omega

/-- An update at a differing coordinate changes exactly one wire. -/
theorem hammingDist_updateToward {n : ℕ} (x y : Basis n) (q : Fin n)
    (hq : x q ≠ y q) :
    hammingDist x (updateToward x y q) = 1 := by
  unfold hammingDist
  have hfilter :
      Finset.univ.filter (fun r => x r ≠ updateToward x y q r) = {q} := by
    ext r
    by_cases hr : r = q
    · subst r
      simp [hq]
    · simp [updateToward, hr]
  rw [hfilter]
  simp

/-- Choose a coordinate at which two distinct basis states differ. -/
noncomputable def differingWire {n : ℕ} (x y : Basis n) (hxy : x ≠ y) : Fin n :=
  Classical.choose (by
    by_contra h
    apply hxy
    funext q
    exact not_ne_iff.mp (not_exists.mp h q))

/-- The coordinate chosen by `differingWire` genuinely differs. -/
theorem differingWire_spec {n : ℕ} (x y : Basis n) (hxy : x ≠ y) :
    x (differingWire x y hxy) ≠ y (differingWire x y hxy) :=
  Classical.choose_spec (by
    by_contra h
    apply hxy
    funext q
    exact not_ne_iff.mp (not_exists.mp h q))

/-- A simple Gray path from `x` to `y`, changing one differing bit per step. -/
noncomputable def grayPath {n : ℕ} (x y : Basis n) : List (Basis n) :=
  if hxy : x = y then [x]
  else
    x :: grayPath (updateToward x y (differingWire x y hxy)) y
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt x y (differingWire x y hxy)
    (differingWire_spec x y hxy)

/-- A Gray path starts at its first argument. -/
@[simp]
theorem grayPath_head {n : ℕ} (x y : Basis n) :
    (grayPath x y).head? = some x := by
  rw [grayPath]
  split <;> rfl

/-- A Gray path is never empty. -/
theorem grayPath_ne_nil {n : ℕ} (x y : Basis n) : grayPath x y ≠ [] := by
  intro h
  have hhead := grayPath_head x y
  simp [h] at hhead

/-- A Gray path ends at its second argument. -/
@[simp]
theorem grayPath_last {n : ℕ} (x y : Basis n) :
    (grayPath x y).getLast? = some y := by
  rw [grayPath]
  split
  next hxy => subst y; rfl
  next hxy =>
    rw [List.getLast?_cons_of_ne_nil (grayPath_ne_nil _ _)]
    exact grayPath_last _ _
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt _ _ _ (differingWire_spec _ _ _)

private theorem chain'_cons_of_head {α : Type*} {R : α → α → Prop}
    {a b : α} {tail : List α} (hhead : tail.head? = some b)
    (hab : R a b) (htail : List.IsChain R tail) :
    List.IsChain R (a :: tail) := by
  cases tail with
  | nil => simp at hhead
  | cons c tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst c
      exact List.IsChain.cons_cons hab htail

/-- Successive states on a Gray path differ in exactly one coordinate. -/
theorem grayPath_consecutive_diff_one {n : ℕ} (x y : Basis n) :
    List.IsChain (fun a b => hammingDist a b = 1) (grayPath x y) := by
  rw [grayPath]
  split
  next hxy => exact List.IsChain.singleton x
  next hxy =>
    apply chain'_cons_of_head (grayPath_head _ _)
    · exact hammingDist_updateToward x y (differingWire x y hxy)
        (differingWire_spec x y hxy)
    · exact grayPath_consecutive_diff_one _ _
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt _ _ _ (differingWire_spec _ _ _)

/-- Distance to the destination strictly decreases along a Gray path. -/
theorem grayPath_distance_strict {n : ℕ} (x y : Basis n) :
    List.IsChain (fun a b => hammingDist b y < hammingDist a y) (grayPath x y) := by
  rw [grayPath]
  split
  next hxy => exact List.IsChain.singleton x
  next hxy =>
    apply chain'_cons_of_head (grayPath_head _ _)
    · exact hammingDist_updateToward_lt x y (differingWire x y hxy)
        (differingWire_spec x y hxy)
    · exact grayPath_distance_strict _ _
termination_by hammingDist x y
decreasing_by
  exact hammingDist_updateToward_lt _ _ _ (differingWire_spec _ _ _)

private theorem measure_lt_of_mem_tail {α : Type*} (measure : α → ℕ)
    {a : α} {tail : List α}
    (hchain : List.IsChain (fun x y => measure y < measure x) (a :: tail))
    {z : α} (hz : z ∈ tail) : measure z < measure a := by
  induction tail generalizing a with
  | nil => simp at hz
  | cons b tail ih =>
      cases hchain with
      | cons_cons hab htail =>
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hab
          · exact lt_trans (ih htail hz) hab

private theorem nodup_of_measure_chain {α : Type*} (measure : α → ℕ) :
    ∀ {states : List α},
      List.IsChain (fun x y => measure y < measure x) states → states.Nodup
  | [], _ => by simp
  | a :: tail, hchain => by
      rw [List.nodup_cons]
      constructor
      · intro ha
        exact (Nat.lt_irrefl _ (measure_lt_of_mem_tail measure hchain ha))
      · apply nodup_of_measure_chain measure
        cases tail with
        | nil => exact List.IsChain.nil
        | cons b tail =>
            cases hchain with
            | cons_cons _ htail => exact htail

/-- A Gray path never visits a basis state twice. -/
theorem grayPath_nodup {n : ℕ} (x y : Basis n) : (grayPath x y).Nodup :=
  nodup_of_measure_chain (fun state => hammingDist state y)
    (grayPath_distance_strict x y)

/-- A Gray path between distinct states contains at least its two endpoints. -/
theorem grayPath_length_ge_two {n : ℕ} {x y : Basis n} (hxy : x ≠ y) :
    2 ≤ (grayPath x y).length := by
  rw [grayPath]
  simp only [hxy, ↓reduceDIte, List.length_cons]
  exact Nat.succ_le_succ (List.length_pos_iff.mpr (grayPath_ne_nil _ _))

end QuantumCircuit
