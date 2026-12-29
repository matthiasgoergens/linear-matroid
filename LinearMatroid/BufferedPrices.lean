import Std

/-! Discarded keys use the sparse separators, retained keys use
the final in-buffer sorts. -/
namespace LinearMatroid.BufferedPrices

theorem buffers (t n m leaves splits : Nat)
    (full : leaves*t ≤ n) (size : n ≤ m*t)
    (tree : leaves = splits+1) (pos : 0 < t) : splits < m := by
  have := Nat.le_trans full size
  have := Nat.le_of_mul_le_mul_right this pos
  omega

/-- Mass scaled to integers. The reward is smaller than the marking
denominator by a factor of t. -/
theorem boost (t f mass live next : Nat)
    (small : t*f*live ≤ mass) (step : next ≤ mass + f*live) :
    t*next ≤ (t+1)*mass := by
  have h := Nat.mul_le_mul_left t step
  rw [Nat.mul_add,←Nat.mul_assoc] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Indices i and j count separators through the left and right
prices. A retained endpoint needs no probe. -/
theorem witness (w : Nat → Nat) (chain : Nat → Nat)
    (m x y i j : Nat) (retained : Nat → Prop)
    (sorted : ∀ a b, 0 < a → a < b → b ≤ m → w (chain a) < w (chain b))
    (both : retained x → retained y → w x < w y)
    (l : ¬retained x → 0 < i ∧ w x < w (chain i))
    (r : ¬retained y → j < m ∧ w (chain (j+1)) < w y)
    (lr : retained x → j < m → w x < w (chain (j+1)))
    (rl : retained y → 0 < i → w (chain i) < w y)
    (price : i ≤ j) : w x < w y := by
  by_cases a : retained x
  · by_cases b : retained y
    · exact both a b
    exact Nat.lt_trans (lr a (r b).1) (r b).2
  by_cases b : retained y
  · exact Nat.lt_trans (l a).2 (rl b (l a).1)
  exact Nat.lt_trans (l a).2 (Nat.lt_trans
    (sorted i (j+1) (l a).1 (by omega) (r b).1) (r b).2)

end LinearMatroid.BufferedPrices
