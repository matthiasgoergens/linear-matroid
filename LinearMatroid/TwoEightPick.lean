import LinearMatroid.TwoEightPlan
import LinearMatroid.TwoSampleRank

/-! The two-ended sorted pass. One sample and one map on its final
rejection mask work uniformly for every remaining priority assignment. -/
namespace LinearMatroid.Two.Eight
open Offline

/-- Retain the batch-dependent rounding cost until we know the
comparison cost of that very same pass. -/
theorem sample_plan_volume {s t : Tree} {marks : Test → IDs} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (P : Plan K s t marks (cost s) (cost s)) :
    size t = 0 ∧ (ids t).Nodup ∧
      8*(ids t).length ≤ (ids s).length + 7*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids t, a x = true ↔ hit w t x) →
        (∀ x ∈ ids s, decide (x ∈ marks a) = true → hit w s x) ∧
        8*((ids t).length + ((ids s).filter (fun x => !(decide (x ∈ marks a)))).length) ≤ 5*(ids s).length + 119*cost s := by
  have upper := P.upper
  have small := P.sub.nodup nd
  refine ⟨by omega,small,P.high,?_⟩
  intro w hw inj a ans
  constructor
  · intro x _ hx
    obtain ⟨y,hy,ay,_,guard⟩ := P.link w hw inj a x (of_decide_eq_true hx)
    exact guard.rejected ((ans y hy).mp ay)
  · have count := P.count a
    rw [rank_count small inj ans] at count
    have part := P.part a
    have residual := Forest.pay _ _ (part.nodup nd) part.subset
    have high := P.high
    have pops := P.pops
    omega


def sampleData (s : Tree) : Tree × (Test → IDs) := prepare s

def pick (s : Tree) : Tree × (Test → Test) :=
  let data := sampleData s
  (data.1, fun a =>
    let marked := data.2 a
    fun x => decide (x ∈ marked))

theorem pick_sub {s : Tree} {K : Worlds} (nd : (ids s).Nodup) (sort : Sorted K s) :
    (ids (pick s).1).Sublist (ids s) :=
  (prepare_spec s nd sort).sub

theorem pick_volume {s : Tree} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (sort : Sorted K s) :
    size (pick s).1 = 0 ∧ (ids (pick s).1).Nodup ∧
      8*(ids (pick s).1).length ≤ (ids s).length + 7*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids (pick s).1, a x = true ↔ hit w (pick s).1 x) →
        (∀ x ∈ ids s, (pick s).2 a x = true → hit w s x) ∧
        8*((ids (pick s).1).length + ((ids s).filter (fun x => !((pick s).2 a x))).length) ≤ 5*(ids s).length + 119*cost s := by
  exact sample_plan_volume nd empty big (prepare_spec s nd sort)

end LinearMatroid.Two.Eight
