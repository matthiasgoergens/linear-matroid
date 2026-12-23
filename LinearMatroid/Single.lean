import LinearMatroid.Decision

/-!
Single-quota selection. Arbitrary priorities are allowed, including ties.
The labels distinguish occurrences, and the statement counts occurrences
at or above every threshold using their original priorities.
-/
namespace LinearMatroid.Quota
open Offline

def flat (x : Nat) : IDs → Hierarchy
  | [] => .leaf x
  | y :: ys => .join (.leaf x) (flat y ys)

@[simp] theorem labels_flat (x : Nat) (xs : IDs) : labels (flat x xs) = x :: xs := by
  induction xs generalizing x <;> simp_all [flat,labels]

theorem flat_all (x : Nat) (xs : IDs) : Feasible (flat x xs) (x :: xs) := by
  induction xs generalizing x with
  | nil => exact .inr rfl
  | cons y ys ih => exact ⟨[x],y::ys,.inr rfl,ih y,.refl _⟩

/-- The ordinary quota counts occurrences, so duplicates in the *values*
are legal. For an input-order subsequence the only constraint is its size. -/
theorem flat_iff {x : Nat} {xs ys : IDs} (k : Nat) (h : ys.Sublist (x::xs)) :
    Feasible (.cap k (flat x xs)) ys ↔ ys.length ≤ k :=
  ⟨fun ok => ok.2,fun le => ⟨fits_sublist (flat_all x xs) h,le⟩⟩

theorem above_filter (t : Nat) (w : Weight) (xs : IDs) :
    above t (xs.map w) = (xs.filter (fun x => decide (t ≤ w x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs by rfl, List.map_append, above_append, ih,
        List.filter_append,List.length_append]
    have ne : ¬ t ≤ w x ↔ w x < t := Nat.not_le
    by_cases h : t ≤ w x
    · simp [above, Sync.low_cons, h, Nat.not_lt.mpr h]
    · simp [above, Sync.low_cons,h,ne.mp h]

/-- An optimum for a flat cap hits the obvious upper bound simultaneously
at all thresholds. The lower bound uses a different feasible competitor
for each threshold, namely its first k qualifying occurrences. -/
theorem optimal_flat {x : Nat} {xs : IDs} {w : Weight} {k : Nat} {ys : IDs}
    (sub : ys.Sublist (x::xs)) (h : Optimal (.cap k (flat x xs)) w ys) (t : Nat) :
    above t (ys.map w) = min k (above t ((x::xs).map w)) := by
  let f := fun i => decide (t ≤ w i)
  let high := (x::xs).filter f
  let rival := high.take k
  have highSub : high.Sublist (x::xs) := List.filter_sublist
  have rivalSub : rival.Sublist high := List.take_sublist _ _
  have fits := (flat_iff k (rivalSub.trans highSub)).mpr (by simp [rival]; omega)
  have ge := (h.2 rival fits).2.2 t
  have all : rival.filter f = rival := List.filter_eq_self.mpr fun i hi =>
    (List.mem_filter.mp (rivalSub.subset hi)).2
  rw [above_filter, show (fun i => decide (t ≤ w i)) = f by rfl, all] at ge
  have len : rival.length = min k (above t ((x::xs).map w)) := by
    rw [above_filter]; simp [rival,high,f]
  have le : above t (ys.map w) ≤ above t ((x::xs).map w) := by
    rw [above_filter,above_filter]
    exact (sub.filter f).length_le
  have cap := (flat_iff k sub).mp h.1
  have short : above t (ys.map w) ≤ ys.length := by
    rw [above_filter]
    exact List.length_filter_le _ _
  omega

end LinearMatroid.Quota

namespace LinearMatroid.Decision
open Offline Quota

/-- The same tree works for all weights. The selected labels are in input
order. Their cardinality is min(k,n), and their score multiset consists
of the largest min(k,n) input scores, with multiplicity. -/
theorem selection (xs : IDs) (k : Nat) (nd : xs.Nodup) :
    ∃ c, localTo xs c ∧ depth c ≤ 65536*xs.length ∧ ∀ w,
      let ys := xs.filter (execute w c)
      ys.length = min k xs.length ∧
        ∀ t, above t (ys.map w) = min k (above t (xs.map w)) := by
  cases xs with
  | nil => exact ⟨.answer (fun _ => false), trivial, Nat.le_refl _, by simp⟩
  | cons x xs =>
    obtain ⟨c,hc,depth,correct⟩ :=
      laminar (.cap k (flat x xs)) (by simpa [labels] using nd)
    simp only [labels,labels_flat] at hc depth correct
    refine ⟨c,hc,depth,fun w => ?_⟩
    have bound := optimal_flat List.filter_sublist (correct w)
    exact ⟨by simpa only [above_zero,List.length_map] using bound 0, bound⟩

end LinearMatroid.Decision
