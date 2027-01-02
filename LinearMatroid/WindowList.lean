import Std

namespace LinearMatroid.WindowList

/-- Leaf mass of paths ever exceeding the error fraction 1/4.
Stop counting a path as soon as it crosses. -/
inductive Cross : Nat → Nat → Nat → Prop
  | high {m k : Nat} (bad : m < 4*k) : Cross m k m
  | bottom {m k : Nat} : Cross m k 0
  | split {m n k l a b : Nat} (left : Cross m k a) (right : Cross n l b) :
      Cross (m+n) (k+l) (a+b)

theorem maximal {n k lost : Nat} (path : Cross n k lost) : lost ≤ 4*k := by
  induction path <;> omega

/-- Only the current list is sampled. Even a much larger original list
can be used to bound the number of survivors. -/
theorem filter {α : Type} (active : List α) (err obs : α → Rat)
    (accuracy : ∀ x ∈ active, err x ≤ obs x + 1/32 ∧ obs x ≤ err x + 1/32) :
    let keep := active.filter (fun x => decide (obs x ≤ 9/32))
    (∀ x ∈ active, err x ≤ 1/4 → x ∈ keep) ∧
    (∀ x ∈ keep, err x ≤ 5/16) := by
  simp only [List.mem_filter, decide_eq_true_eq]
  grind

/-- At the root a separated code allows exact identification of the
promised mask without resolving its few remaining errors. -/
theorem unique {α : Type} (err dist : α → Rat) (a : α)
    (good : err a ≤ 1/10) (triangle : ∀ x, dist x ≤ err x + err a)
    (sep : ∀ x, x ≠ a → 2/5 ≤ dist x)
    (obs : α → Rat) (x : α) (best : obs x ≤ obs a)
    (lo : err x ≤ obs x + 1/32) (hi : obs a ≤ err a + 1/32) :
    x = a := by
  by_cases h : x = a
  · exact h
  have := sep x h
  have := triangle x
  grind

/-- A linear growth of the per-label budget with depth is affordable.
For a random path each child is charged at most the larger child's
potential. A split of size at least two has child size at most 2m/3. -/
theorem budget {m child i : Nat} (small : 3*child ≤ 2*m) :
    m*(i+1) + child*(3*(i+1)+9) ≤ m*(3*i+9) := by
  have := Nat.mul_le_mul_right (i+4) small
  grind

end LinearMatroid.WindowList
