import LinearMatroid.TwoSample

/-! Executable sorted sampling pass for the elementary two-ended solver.
The caller may materialise the list of marked labels once and cache it. -/
namespace LinearMatroid.Two
open Offline

def sampleData (s : Tree) : Tree × (Test → IDs) := Sample.prepare s

def pick (s : Tree) : Tree × (Test → Test) :=
  let data := sampleData s
  (data.1, fun a =>
    let marked := data.2 a
    fun x => decide (x ∈ marked))

theorem pick_sub {s : Tree} {K : Worlds} (nd : (ids s).Nodup) (sort : Sorted K s) :
    (ids (pick s).1).Sublist (ids s) :=
  (Sample.prepare_spec s nd sort).sub

theorem pick_volume {s : Tree} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (sort : Sorted K s) :
    size (pick s).1 = 0 ∧ (ids (pick s).1).Nodup ∧
      4*(ids (pick s).1).length ≤ (ids s).length + 3*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids (pick s).1, a x = true ↔ hit w (pick s).1 x) →
        (∀ x ∈ ids s, (pick s).2 a x = true → hit w s x) ∧
        4*((ids (pick s).1).length + ((ids s).filter (fun x => !((pick s).2 a x))).length) ≤ 3*(ids s).length + 27*cost s := by
  exact sample_plan_volume nd empty big (Sample.prepare_spec s nd sort)

theorem pick_spec {s : Tree} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (few : 54*cost s ≤ (ids s).length) (sort : Sorted K s) :
    size (pick s).1 = 0 ∧ (ids (pick s).1).Nodup ∧
      4*(ids (pick s).1).length ≤ (ids s).length + 3*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids (pick s).1, a x = true ↔ hit w (pick s).1 x) →
        (∀ x ∈ ids s, (pick s).2 a x = true → hit w s x) ∧
        8*((ids (pick s).1).length + ((ids s).filter (fun x => !((pick s).2 a x))).length) ≤ 7*(ids s).length := by
  exact sample_plan_bounded nd empty big few (Sample.prepare_spec s nd sort)

end LinearMatroid.Two
