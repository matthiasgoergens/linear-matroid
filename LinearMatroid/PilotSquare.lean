import LinearMatroid.ThinnedSquare
import LinearMatroid.MaskBoundary

/-! Charges for PILOT_SQUARE.md, in common-denominator counts. -/
namespace LinearMatroid.PilotSquare


/-- Per-label charge as an additive identity, both signs allowed. -/
theorem tilt (p D V : Nat) (sub : D ≤ V) (bit : V ≤ 1) :
    let paid := p + 144*D + 16*(1-D)
    let selected := p*D + 16*(V-D)
    paid + 64*V + 48 + 4*(p*D) = 64 + p + 4*selected + 192*D := by
  intro paid selected
  unfold paid selected
  omega

/-- Induction constant for the boundary with changes of either sign.
The two branches correspond to the endpoints b=0,1 of the second
slice's mean. -/
theorem slice (a b : Rat)
    (hb : 0 ≤ b) (ub : b ≤ 1) :
    30*a*(1-a) + 5*(a-b)*(a-b) ≤ 9 := by
  have := MaskBoundary.sq (5*a-3)
  have := MaskBoundary.sq (5*a-2)
  have := Rat.mul_nonneg hb (show 0 ≤ 1-b by grind)
  by_cases h : 2*a ≤ 1
  · have := Rat.mul_nonneg (show 0 ≤ 1-2*a by grind) (show 0 ≤ 1-b by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 2*a-1 by grind) hb
    grind

/-- Distinct insertions save a full label or a ticket. -/
theorem volatility (v s d count changes : Rat)
    (hc : 0 ≤ count) (hd : 0 ≤ d)
    (victims : count ≤ 9*s) (inc : changes ≤ 2*d)
    (sharp : 5*(v*v) ≤ count*changes) :
    5*(v*v) ≤ 18*(s*d) := by
  have := Rat.mul_nonneg hc (show 0 ≤ 2*d-changes by grind)
  have := Rat.mul_nonneg hd (show 0 ≤ 9*s-count by grind)
  grind

theorem young (v s d : Rat) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (bound : 5*(v*v) ≤ 18*(s*d)) : 60*v ≤ 750*s + 5*d := by
  have := Rat.mul_nonneg hs hd
  have := MaskBoundary.sq (750*s-5*d)
  by_cases h : 60*v ≤ 750*s + 5*d
  · exact h
  have := Rat.mul_pos (show 0 < 60*v-(750*s+5*d) by grind)
    (show 0 < 60*v+(750*s+5*d) by grind)
  grind

/-- Saving is in units of nine times the comparison-volume charge.
u counts mistakes on sampled pilot labels, scaled back by three. -/
theorem mixture (n d s v u a b c : Rat)
    (base : 9*s ≤ a) (down : 3*n/16 - 4*d/5 ≤ b)
    (up : d-u-2*v ≤ c) (credit : 60*v ≤ 750*s + 5*d) :
    225*n/16-72*u ≤ 200*a+75*b+72*c := by grind

theorem threshold (n k u pay : Rat) (hn : 0 ≤ n)
    (pilot : 2000*u ≤ 313*n) (errors : 2000*k ≤ 313*n)
    (bill : 347*9*pay + 225*n/16 ≤ 347*(4*n+32*k)+72*u) :
    400000*pay + n ≤ 400000*n := by grind

end LinearMatroid.PilotSquare
