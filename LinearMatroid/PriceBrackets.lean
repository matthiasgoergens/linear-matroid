import LinearMatroid.CountBands

/-! Bracketing marginal counts via two modular perturbations.
The min inequality uses meet and join from the uncrossing argument. -/
namespace LinearMatroid.PriceBrackets

/-- Let x minimise the more expensive objective at the larger
prefix, y the cheaper objective at the smaller prefix. The crossed
candidates use their meet at the smaller prefix with the high price
and their join at the larger prefix with the low price. -/
theorem compareMin (bigHigh smallHigh bigLow smallLow
    x y meet join px pmeet : Rat)
    (optX : bigHigh = x+px) (optY : smallLow = y)
    (tryMeet : smallHigh ≤ meet+pmeet) (tryJoin : bigLow ≤ join)
    (submod : meet+join ≤ x+y) (mono : pmeet ≤ px) :
    bigLow-smallLow ≤ bigHigh-smallHigh := by grind

/-- Clip a hidden correction to the paid interval. -/
theorem clipped (a r e : Nat) (bound : e ≤ a-r) :
    r * e ≤ a*a :=
  Nat.le_trans (Nat.mul_le_mul_left r bound) (CountBands.tail a r)

/-- Even independently computed bands need not be nested. -/
theorem movement (old new before after k : Nat)
    (x : old ≤ 2*before) (y : new ≤ 2*after)
    (tri : k ≤ old+new) : k ≤ 2*(before+after) := by omega

/-- Clear denominators after setting q = s^4, the reciprocal
sampling rate in each of the two repair levels. -/
theorem stage (s q D volume errors leaves : Rat)
    (pos : 0 < s) (pq : 1 ≤ q) (nonneg : 0 ≤ errors)
    (size : s*volume ≤ q*q*D) (loss : s*q*errors ≤ D)
    (bill : q*q*leaves ≤ 4*volume + 4*q*q*errors + 4*q*q*q*errors) :
    s*leaves ≤ 12*D := by
  have p : 0 < q := by grind
  have a := Rat.mul_le_mul_of_nonneg_left loss (Rat.le_of_lt (Rat.mul_pos p p))
  have b := Rat.mul_le_mul_of_nonneg_left pq (Rat.mul_nonneg
    (Rat.le_of_lt (Rat.mul_pos pos (Rat.mul_pos p p))) nonneg)
  have c := Rat.mul_le_mul_of_nonneg_left bill (Rat.le_of_lt pos)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p p)
  grind

end LinearMatroid.PriceBrackets
