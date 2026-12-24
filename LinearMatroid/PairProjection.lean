import LinearMatroid.PairEnvelope

/-! Reverse scan of a projection chain. The potential is the rank of the
unprocessed prefix over the remaining basis labels. -/
namespace LinearMatroid.PairProjection
open PairEnvelope
variable {α : Type}

/-- A last removed basis label that breaks spanning makes a good pair. -/
theorem pivot (M : Rank α) (A : Mask α) (x b : α)
    (before : M.r (add x (add b A)) ≤ M.r (add b A))
    (after : M.r A < M.r (add x A)) : good M A x b := by
  have eq : add x (add b A) = add b (add x A) := by
    funext y; simp [add,or_left_comm]
  rw [eq] at before
  have := M.step b (add x A)
  have := M.step b A
  have := M.step x A
  unfold good
  omega

/-- Cutting k rows lowers the total rank at least once, so the
rank excess over the remaining rows increases by at most k-1. -/
theorem charge (t k r s y z : Nat) (small : k ≤ t) (removed : y = z+k)
    (lost : s < r) (base : z ≤ s) (old : y ≤ r) :
    1 + (s-z) ≤ t + (r-y) := by omega

/-- Each singleton spends one unit. A paired step can create up to
t-1 units. Reverse order lets the initial potential be zero. -/
inductive Scan (t : Nat) : Nat → Nat → Nat → Prop
  | stop (p : Nat) : Scan t p 0 0
  | single {p p' n m} : 1+p' ≤ p → Scan t p' n m → Scan t p (n+1) m
  | paired {p p' n m} : 1+p' ≤ t+p → Scan t p' n m → Scan t p (n+1) (m+1)

theorem width {t p n m : Nat} (s : Scan t p n m) : n ≤ t*m+p := by
  induction s with
  | stop => simp
  | single => omega
  | paired => rw [Nat.mul_add,Nat.mul_one]; omega

end LinearMatroid.PairProjection
