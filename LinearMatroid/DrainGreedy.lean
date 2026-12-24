import LinearMatroid.LocalOrder
import LinearMatroid.SoftOrder

/-! Greedy on first reports. The rank interface scans a reversed list,
so the tail contains earlier reports. -/
namespace LinearMatroid.DrainGreedy
open Classical Offline SoftOrder LocalOrder
noncomputable section

def hitsLow (M : Rank Nat) (w : Weight) (t : Nat) (x : Nat) (earlier : IDs) :=
  w x < t ∧ takeItem M allItems x earlier

theorem loss (M : Rank Nat) (w : Weight) (t : Nat) (ys : IDs) :
    tally (takeItem M allItems) ys ≤ tally (hitsLow M w t) ys +
      ys.countP (fun x => decide (t ≤ w x)) := by
  induction ys with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally,List.countP_cons,decide_eq_true_eq,hitsLow] at *
    by_cases a : w x < t <;> by_cases b : takeItem M allItems x xs <;>
      simp [a,b] <;> split <;> omega

theorem extend (P : Nat → IDs → Prop) (xs ys : IDs) :
    tally P ys ≤ tally P (xs ++ ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,tally]; omega

theorem deficit (M : Rank Nat) {xs : IDs} {reports : List IDs} {w : Weight} {e : Nat}
    (d : Drain xs reports w e) (nd : xs.Nodup) (t : Nat) :
    M.r (fun x => x ∈ xs ∧ w x < t) ≤
      tally (hitsLow M w t) reports.flatten.reverse + e := by
  obtain ⟨perm,cov⟩ := d.covers nd
  let q := xs.countP (cheap w t)
  let ys := reports.flatten
  let a := ys.take (q+e)
  let b := ys.drop (q+e)
  have eq : a ++ b = ys := List.take_append_drop _ _
  have split : ys.reverse = b.reverse ++ a.reverse := by
    rw [← List.reverse_append,eq]
  have none : b.countP (cheap w t) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx h
    have both : (a ++ b).Nodup := eq.symm ▸ (show ys.Nodup from perm.nodup_iff.mpr nd)
    exact (List.nodup_append.mp both).2.2 x
      (cov t x (perm.subset (List.mem_of_mem_drop hx)) (of_decide_eq_true h)) x hx rfl
  have cheapCount : a.countP (cheap w t) = q := by
    have c : (a++b).countP (cheap w t) = q := by rw [eq]; exact perm.countP_eq _
    rwa [List.countP_append,none,Nat.add_zero] at c
  have sum (l : IDs) : l.countP (cheap w t) +
      l.countP (fun x => decide (t ≤ w x)) = l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      simp only [cheap,decide_eq_true_eq] at *
      split <;> split <;> omega
  let L : Mask Nat := fun x => x ∈ xs ∧ w x < t
  have monot := total M L allItems a.reverse
  have iden : pool L allItems a.reverse = seen allItems a.reverse := by
    funext x
    apply propext
    refine ⟨?_,Or.inr⟩
    rintro (h|h)
    · exact ⟨List.mem_reverse.mpr (cov t x h.1 h.2),trivial⟩
    exact h
  rw [iden,← greedy_rank] at monot
  have z := loss M w t a.reverse
  rw [List.countP_reverse] at z
  have s := sum a
  have length : a.length ≤ q+e := by simp [a,Nat.min_le_left]
  change M.r L ≤ tally (hitsLow M w t) ys.reverse + e
  rw [split]
  have add := extend (hitsLow M w t) b.reverse a.reverse
  omega

end
end LinearMatroid.DrainGreedy
