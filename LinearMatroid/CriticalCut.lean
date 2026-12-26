import LinearMatroid.SampleCut
import LinearMatroid.HalfGraph

/-! CRITICAL_CUT.md. Prices and comparison costs may be scaled by
a common denominator. The budgets are unnormalised over the prior. -/
namespace LinearMatroid.CriticalCut
open SampleCut Freeze FlatPacking
variable {α : Type}

/-- A hardest prior charges every call and credits every certified
decision. On a zero-progress branch we may pay the full optimum again. -/
theorem credit (a n trials gap cost paid fixed stalled : Nat)
    (bound : stalled ≤ trials) (few : fixed ≤ trials*n)
    (optimal : trials*(a*n+gap) ≤ cost + a*paid +
       a*(trials*n-fixed) + stalled*gap) :
    a*fixed + (trials-stalled)*gap ≤ cost + a*paid := by
  rw [Nat.mul_add, Nat.mul_left_comm trials a,Nat.mul_sub] at optimal
  have := Nat.mul_le_mul_left a few
  have := Nat.mul_le_mul_right gap bound
  rw [Nat.sub_mul]
  omega

/-- If D spans a set X, solving on D ∪ X rejects at least |X|
labels when X is disjoint from D. Also gives the rank defect for
incomplete span. -/
theorem outside (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (X D : Mask α) (x d a cost : Nat) (indep : M.r D = d)
    (paid : a*(d+x - M.r (join D X)) ≤ cost) :
    a*(x - inc M D X) ≤ cost := by
  rw [expansion M xs full,indep,Nat.add_sub_add_left] at paid
  exact paid

theorem neighbourhood {a l d x : Nat} (rate : l ≤ a)
    (localCost : a*x ≤ l*(d+x)) : (a-l)*x ≤ l*d := by
  rw [Nat.mul_add] at localCost
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right x rate
  omega

theorem cut {a n r s u v : Nat} (rank : r ≤ n) (dual : s ≤ n)
    (first : a*(n-r) ≤ u) (second : a*(n-s) ≤ v) :
    a*(2*n-(r+s)) ≤ u+v := by
  rw [show 2*n-(r+s) = n-r+(n-s) by omega, Nat.mul_add]
  exact Nat.add_le_add first second

private theorem cap (xs : List α) (f : Mask α → Nat) (r : Nat)
    (h : ∀ S, f S ≤ r) : mass xs f ≤ 2^xs.length * r := by
  induction xs generalizing f with
  | nil => simpa [mass] using h (fun _ => False)
  | cons x xs ih =>
    rw [mass,List.length_cons,Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc,
        Nat.two_mul]
    exact Nat.add_le_add (ih f h) (ih _ (fun S => h (flip x S)))

/-- For a half sample let saved count the total discount relative to
price a per sampled label. The rank gap pays for BOTH that discount
and the average rank shortfall of the sample. All sums are over masks. -/
theorem pressure (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (a cost saved : Nat)
    (creditHalf : a*(2^xs.length * xs.length) + 2*saved ≤
      2*cost + 2*(a*mass xs (fun S => tally (weak M S) xs))) :
    a*(2^xs.length * xs.length) + 2*saved +
      4*(a*(2^xs.length * M.r allItems - mass xs M.r)) ≤
      2*cost + 4*(a*(2^xs.length * M.r allItems)) := by
  have b := cap xs M.r (M.r allItems)
    (fun _ => HalfGraph.mono M xs full (fun _ _ => trivial))
  rw [keep_identity M xs full nd, Nat.mul_left_comm a 2] at creditHalf
  have := Nat.mul_le_mul_left a b
  rw [Nat.mul_sub]
  omega

end LinearMatroid.CriticalCut
