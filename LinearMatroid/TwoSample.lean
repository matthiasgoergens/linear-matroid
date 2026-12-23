import LinearMatroid.TwoSamplePlan
import LinearMatroid.TwoSampleRank

/-! The two-ended sorted pass. One sample and one map on its final
rejection mask work uniformly for every remaining priority assignment. -/
namespace LinearMatroid.Two
open Offline

/-- Retain the batch-dependent rounding cost until we know the
comparison cost of that very same pass. -/
theorem sample_plan_volume {s t : Tree} {marks : Test → IDs} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (P : Sample.Plan K s t marks (cost s) (cost s)) :
    size t = 0 ∧ (ids t).Nodup ∧
      4*(ids t).length ≤ (ids s).length + 3*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids t, a x = true ↔ hit w t x) →
        (∀ x ∈ ids s, decide (x ∈ marks a) = true → hit w s x) ∧
        4*((ids t).length + ((ids s).filter (fun x => !(decide (x ∈ marks a)))).length) ≤ 3*(ids s).length + 27*cost s := by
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

theorem sample_plan_bounded {s t : Tree} {marks : Test → IDs} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (few : 54*cost s ≤ (ids s).length) (P : Sample.Plan K s t marks (cost s) (cost s)) :
    size t = 0 ∧ (ids t).Nodup ∧
      4*(ids t).length ≤ (ids s).length + 3*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids t, a x = true ↔ hit w t x) →
        (∀ x ∈ ids s, decide (x ∈ marks a) = true → hit w s x) ∧
        8*((ids t).length + ((ids s).filter (fun x => !(decide (x ∈ marks a)))).length) ≤ 7*(ids s).length := by
  obtain ⟨cl,nt,high,pass⟩ := sample_plan_volume nd empty big P
  refine ⟨cl,nt,high,fun w hw inj a ans => ?_⟩
  obtain ⟨safe,volume⟩ := pass w hw inj a ans
  exact ⟨safe,by omega⟩

theorem sample_pass_bounded {s : Tree} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (few : 54*cost s ≤ (ids s).length) (sort : Sorted K s) :
    ∃ t : Tree, ∃ mark : Test → Test, size t = 0 ∧ (ids t).Nodup ∧
      4*(ids t).length ≤ (ids s).length + 3*cost s ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids t, a x = true ↔ hit w t x) →
        (∀ x ∈ ids s, mark a x = true → hit w s x) ∧
        8*((ids t).length + ((ids s).filter (fun x => !(mark a x))).length) ≤ 7*(ids s).length := by
  obtain ⟨t,marks,P⟩ := Sample.build s nd sort
  exact ⟨t,fun a x => decide (x ∈ marks a),sample_plan_bounded nd empty big few P⟩

theorem sample_pass {s : Tree} {K : Worlds}
    (nd : (ids s).Nodup) (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (few : 54*cost s ≤ (ids s).length) (sort : Sorted K s) :
    ∃ t : Tree, ∃ mark : Test → Test, size t = 0 ∧ (ids t).Nodup ∧
      ∀ (w : Weight), K w → injective w → ∀ a : Test, (∀ x ∈ ids t, a x = true ↔ hit w t x) →
        (∀ x ∈ ids s, mark a x = true → hit w s x) ∧
        8*((ids t).length + ((ids s).filter (fun x => !(mark a x))).length) ≤ 7*(ids s).length := by
  obtain ⟨t,m,zero,ds,_,pass⟩ := sample_pass_bounded nd empty big few sort
  exact ⟨t,m,zero,ds,pass⟩

end LinearMatroid.Two
