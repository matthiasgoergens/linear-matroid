import LinearMatroid.ChainProbe

namespace LinearMatroid.SharedPrices

/-- The first sampled rank above the winner's price and the last
sampled rank below the loser's price need not be in order. Instead
probe the last sample at or below each price on both sides. -/
theorem bridge (i j u v : Nat) (ordered : i ≤ j)
    (left : u ≤ i) (right : j < v) : u < v := by omega

/-- Recover a block from an internal landmark. -/
theorem earliest {α : Type} (block : α → Nat) (x y z : α)
    (internal : block z = block x) (forward : block x ≤ block y)
    (best : block y ≤ block z) : block y = block x := by omega

/-- A factor 2^b reward after b+c comparisons paid for by a
factor 1+1/2^c increase in total mass. -/
theorem reward (w s b c : Nat) (small : 2^(b+c)*s ≤ w) :
    2^c * (w + 2^b*s) ≤ (2^c+1)*w := by
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc,
      ← Nat.pow_add,Nat.add_comm c b]
  omega

/-- All changes relative to the previous call are paid for out
of the very same cover budget, including dropped triggers. -/
theorem changes (a b c d : Nat) (balance : a = b)
    (loss : a ≤ c+d) : a+b ≤ 2*(c+d) := by omega

/-- Absorb the cost of coding later changes. All variables are
in bits except misses, exceptional labels and unresolved rows. -/
theorem absorb (b t bad extra base edits misses : Nat)
    (scale : 4*t ≤ b)
    (cost : b*bad ≤ base + t*edits)
    (patch : edits ≤ 2*(bad+extra))
    (loss : misses ≤ bad+extra) :
    b*misses ≤ 2*base + 2*b*extra := by
  have a := Nat.mul_le_mul_left t patch
  have h := Nat.mul_le_mul_right (bad+extra) scale
  have m := Nat.mul_le_mul_left b loss
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm t 2] at *
  omega

end LinearMatroid.SharedPrices

namespace LinearMatroid.SharedPrices

/-- Above the largest crossing number only the internal number
is possible, even when many labels share that number. -/
theorem twoPrices (block last : Nat) (neighbour : Nat → Prop)
    (forward : ∀ i, neighbour i → i ≤ block)
    (maximal : ∀ i, neighbour i → i < block → i ≤ last)
    (i j : Nat) (hi : neighbour i) (hj : neighbour j)
    (li : last < i) (lj : last < j) : i = j := by
  have := forward i hi
  have := forward j hj
  have := maximal i hi
  have := maximal j hj
  omega

end LinearMatroid.SharedPrices
