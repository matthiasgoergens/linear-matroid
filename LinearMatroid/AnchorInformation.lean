import Std

namespace LinearMatroid.AnchorInformation

/-- Taking logs bounds the cost of describing the smaller span by a
potential change when splitting a gap of span a+b. -/
theorem span (a b : Nat) :
    (min a b + 1) * (a+b+1) ≤ 2 * ((a+1)*(b+1)) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h]
    have := Nat.mul_le_mul_left (a+1) (show a+b+1 ≤ 2*(b+1) by omega)
    grind
  · rw [Nat.min_eq_right h]
    have := Nat.mul_le_mul_left (b+1) (show a+b+1 ≤ 2*(a+1) by omega)
    grind

/-- Count splits leaving at least k labels on each side. -/
inductive Splits (k : Nat) : Nat → Nat → Prop where
  | stop (s) : Splits k s 0
  | insert {a b x y} (left : Splits k a x) (right : Splits k b y) :
      Splits k (a+b+1) (x+y+if k ≤ min a b then 1 else 0)

theorem deep {k s x : Nat} (tree : Splits k s x) :
    k*x + min k s ≤ s := by
  induction tree with
  | stop => simp; omega
  | @insert a b x y _ _ l r =>
    split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero] <;> omega

theorem crowded {s k : Nat} (h : 4*k < s) : s ≤ 2*(s-2*k) := by omega

/-- Earlier charged stages together cost at most the final stage. -/
theorem last (xs : List Nat)
    (h : xs.Pairwise (fun x y => 2*y ≤ x)) (m : Nat)
    (endBound : ∀ x ∈ xs, 2*x ≤ m) : xs.sum ≤ m := by
  induction xs generalizing m with
  | nil => simp
  | cons x t ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    have := ih b x a
    have := endBound x (by simp)
    simp only [List.sum_cons]; omega

/-- Costs in common integer units after clearing denominators.
Here base covers the O(n) terms in the code and in the stage bill.
2γ + 1/m₁ = 9 / 2^23. -/
theorem absorb (base div bill good bad saved bits : Nat)
    (stages : bill ≤ base + 1024*(good+bad))
    (orientation : good ≤ 8*saved)
    (prefixCode : 8388608*bits ≤ 8388608*base + 65536*saved + 9*bill)
    (information : saved ≤ 2*(div+bits)) :
    good ≤ 20*(div + 2*base + bad) := by omega

end LinearMatroid.AnchorInformation
