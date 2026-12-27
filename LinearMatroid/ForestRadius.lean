import LinearMatroid.ForestLists
import LinearMatroid.BracketRadius
import LinearMatroid.ForecastChain

namespace LinearMatroid.ForestRadius
open BracketRadius

/-- A target missing all old grid points, despite containing the old
source value, must lie strictly inside the old interval. -/
theorem interior (a b p l u : Nat) (old : Inside a b p)
    (meet : Inside l u p) (low : ¬ Inside l u a) (high : ¬ Inside l u b) :
    a < l ∧ u < b := by
  unfold Inside at *
  omega

/-- For an interior interval take the grid step beginning just before l.
If it and its successor miss, even the full target is shorter than
one K-th of the old width. The successor may be beyond the old end. -/
theorem shrink (a b l u start step K : Nat)
    (hi : u < b) (lo : l ≤ u)
    (prev : start ≤ l) (next : l < start+step)
    (stepBound : K*(step-1) < b+1-a)
    (miss : ¬ Inside l u start)
    (missNext : start+step ≤ b → ¬ Inside l u (start+step)) :
    K*(u+1-l) < b+1-a := by
  unfold Inside at *
  have w : u+1-l ≤ step-1 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K w) stepBound

/-- Reset the light-run budget at the start of each n-by-r batch.
Here W is the initial mass and h the number of visits so far. -/
theorem visit (r b W h w u : Nat)
    (bill : r*w ≤ r*W + h*W)
    (light : r*(2^b*u) ≤ W) :
    r*(w + (2^b-1)*u) ≤ r*W + (h+1)*W := by
  have z := Nat.mul_le_mul_left r (Nat.mul_le_mul_right u (Nat.sub_le (2^b) 1))
  rw [Nat.mul_add, Nat.add_mul h, Nat.one_mul]
  omega

theorem batch (r W w : Nat) (pos : 0 < r)
    (bill : r*w ≤ r*W + r*W) : w ≤ 2*W := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm r 2 W]
  omega

/-- Across an edge, a nonsingleton interval at its target forces
a larger interval at its source. Iterate along any surviving walk. -/
theorem grow {α : Type} (E : α → α → Prop) (K : Nat) (pos : 0 < K)
    (width : Nat → α → Nat)
    (pass : ∀ j x y, E x y → 1 < width (j+1) x →
      K * width (j+1) x < width j y)
    {k x y} (w : Walk E k x y) (ns : 1 < width k x) :
    K^k * width k x ≤ width 0 y := by
  induction w with
  | nil => simp
  | @step k x y z e rest ih =>
    have a := pass k x y e ns
    have v := Nat.mul_le_mul_right (width (k+1) x) pos
    rw [Nat.one_mul] at v
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt a)) (ih (by omega))

end LinearMatroid.ForestRadius
