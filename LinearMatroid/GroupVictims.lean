import LinearMatroid.MaskBoundary

/-! A one-sided product-space inequality uses the probability of being
killed on resampling a coordinate. No monotonicity between states. -/
namespace LinearMatroid.GroupVictims
open Posterior MaskBoundary

/-- a,b are conditional means on two states of a coordinate.
j bounds the probability of a downward flip between the slices. -/
theorem liftSlice (a b j : Rat) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hj : a-b ≤ j) (pos : 0 ≤ j) :
    (var a + max (a-b) 0 * max (a-b) 0) *
      (var a + max (a-b) 0 * max (a-b) 0) ≤ var a * var a + j*j := by
  let d := max (a-b) 0
  have r : d ≤ a := by unfold d; grind
  have l : 0 ≤ d := by unfold d; grind
  have u : d ≤ j := by unfold d; grind
  have t := Rat.mul_nonneg (show 0 ≤ a-d by grind) (show 0 ≤ a+d by grind)
  have := sq (1-a)
  have z : 0 ≤ 1-2*var a-d*d := by unfold var; grind
  have := Rat.mul_nonneg z (sq d)
  have := Rat.mul_nonneg (show 0 ≤ j-d by grind) (show 0 ≤ j+d by grind)
  unfold d at *
  grind

/-- Symmetric averaging over two independent draws pays exactly
the variance of the conditional means. -/
theorem mixPair (a b : Rat) :
    var a + var b + max (a-b) 0 * max (a-b) 0 +
      max (b-a) 0 * max (b-a) 0 = a + b - 2*a*b := by
  unfold var
  grind

/-- Integrate over the two draws of the coordinate, holding all
others fixed. The product of two downward indicators is bounded
by one downward indicator. -/
theorem indicator (j : Rat) (lo : 0 ≤ j) (hi : j ≤ 1) : j*j ≤ j := by
  have := Rat.mul_nonneg lo (show 0 ≤ 1-j by grind)
  grind

/-- Lower bounds on a sum of lengths give two simultaneous
component bounds on the length of a larger vector. -/
theorem combineNorm (a b x y u v : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (first : x*x+u*u ≤ a*a) (second : y*y+v*v ≤ b*b) :
    (x+y)*(x+y)+(u+v)*(u+v) ≤ (a+b)*(a+b) := by
  have prod := Rat.mul_nonneg (show 0 ≤ a*a-(x*x+u*u) by grind) (sq b)
  have nn := Rat.add_nonneg (sq x) (sq u)
  have prod2 := Rat.mul_nonneg nn (show 0 ≤ b*b-(y*y+v*v) by grind)
  have := sq (x*v-y*u)
  have prod3 : (x*y+u*v)*(x*y+u*v) ≤ a*b*(a*b) := by grind
  have ab := Rat.mul_nonneg ha hb
  by_cases h : x*y+u*v ≤ a*b
  · grind
  · have := Rat.mul_pos (show 0 < (x*y+u*v)-a*b by grind) (show 0 < (x*y+u*v)+a*b by grind)
    grind

/-- The sampled and absent branches of the keep test. -/
theorem retain (p q r : Rat) (le : r ≤ q) (hi : p ≤ 1) :
    p*q+(1-p)*r ≤ q := by
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ q-r by grind)
  grind

/-- A resampling may replace many labels, but any loss at a
retained label persists on adjoining the entire affected group. -/
theorem witness {α : Type} (M : Rank α) (T U : Mask α) (x : α) (t : List α)
    (sub : Sub T U) (hx : T x) (lost : ¬ takeItem M T x t) :
    ¬ takeItem M U x t := fun h => lost (restrict_take sub hx h)

/-- c is 1 for independent packets and 2 for fixed counts.
Cancel one p in the final second-moment inequality. -/
theorem bonus (p c z L V A R : Rat) (pos : 0 < p) (hc : 0 ≤ c)
    (hv : 0 ≤ V) (charge : A ≤ (1-p)*z) (redraw : R ≤ c*p*A)
    (cs : p*L*(p*L) ≤ V*R) :
    p*L*L ≤ V*c*(1-p)*z := by
  have h := Rat.mul_nonneg hv (show 0 ≤ c*p*A-R by grind)
  have cp := Rat.mul_nonneg hc (show 0 ≤ p by grind)
  have k := Rat.mul_nonneg (Rat.mul_nonneg hv cp) (show 0 ≤ (1-p)*z-A by grind)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos pos (show 0 < p*L*L-V*c*(1-p)*z by grind)
  grind

end LinearMatroid.GroupVictims
