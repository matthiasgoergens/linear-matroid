import LinearMatroid.AdaptiveTrees

/-! Local obligations for one-stage compression and repair. -/
namespace LinearMatroid.RivalRecursion

/-- In a block sorted by position, separated endpoint windows give
strictly ordered representatives, even if chosen from other trees. -/
theorem separated {V : Type} (r : V → Nat) (pos : Nat → V)
    (sorted : ∀ i j, i < j → r (pos i) < r (pos j))
    (x y L u d : Nat) (positive : 0 < L)
    (long : x + 2 * L ≤ y + 1)
    (left : u ≤ r (pos (x + L - 1))) (right : r (pos (y + 1 - L)) ≤ d) :
    u < d := by
  have := sorted (x + L - 1) (y + 1 - L) (by omega)
  omega

/-- The close-pair charge is independent of the size of the block. -/
theorem close (x y L : Nat) (before : x < y)
    (short : ¬ x + 2 * L ≤ y + 1) :
    y - x < 2 * L ∧ x + (y - x) = y := by omega

/-- One sampling outcome. The unit total mass is scaled by tickets. -/
theorem reversed (external internalNear internalFar chargedX chargedY threshold : Nat)
    (small : internalNear < threshold)
    (paid : external + internalFar ≤ chargedX + chargedY) :
    external + internalNear + internalFar < threshold + chargedX + chargedY := by omega

/-- For a child of size v and m keys write x for the parent density.
Child cost in parent units is bounded by v + x*m/512. -/
theorem child (v m x y ratio : Rat) (mpos : 0 ≤ m)
    (density : v = y*m) (ratioBound : 512*y*ratio ≤ 512*y + x) :
    512*(v*ratio) ≤ 512*v + x*m := by
  have := Rat.mul_le_mul_of_nonneg_right ratioBound mpos
  grind

/-- Costs in units of inverse parent log-density. Three repairs each
use at most the parent's key count, the proxy has the entire volume. -/
theorem contraction (n v₁ v₂ v₃ c₁ c₂ c₃ proxy : Rat)
    (nn : 0 ≤ n)
    (size : 32*(v₁+v₂+v₃) ≤ 31*n)
    (a : 512*c₁ ≤ 512*v₁ + n) (b : 512*c₂ ≤ 512*v₂ + n)
    (c : 512*c₃ ≤ 512*v₃ + n) (d : 128*proxy ≤ n) :
    64*(c₁+c₂+c₃+proxy) ≤ 63*n := by grind

end LinearMatroid.RivalRecursion
