import LinearMatroid.RowSketch

/-! Coin rounding for signed matroid rank combinations. For each key
omit deterministic terms and rows where this key loses. -/
namespace LinearMatroid.SignedSketch

structure Coin where
  p : Rat
  sign : Rat
  lo : 0 ≤ p
  hi : p ≤ 1
  unit : sign*sign = 1

def moment : List Coin → Rat → Rat
  | [], z => z*z
  | c::cs, z => (1-c.p)*moment cs (z-c.p*c.sign) +
    c.p*moment cs (z+(1-c.p)*c.sign)

def variance : List Coin → Rat
  | [] => 0
  | c::cs => c.p*(1-c.p) + variance cs

theorem exactMoment (cs : List Coin) (z : Rat) :
    moment cs z = z*z + variance cs := by
  induction cs generalizing z with
  | nil => simp only [moment,variance]; grind
  | cons c cs ih =>
    rw [moment, ih, ih, variance]
    have := c.unit
    grind

theorem total (cs : List Coin) : moment cs 0 ≤ (cs.map Coin.p).sum := by
  rw [exactMoment]
  induction cs with
  | nil => simp [variance]; grind
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,variance]
    have := RowSketch.sq c.p
    grind

/-- Pair deficits in one ordinary matroid. Any two leaves parallel
to a nonloop centre are parallel to one another. -/
theorem star (x a b c ab ac bc : Nat)
    (unit : x ≤ 1)
    (hab : a+b ≤ x+ab) (hac : a+c ≤ x+ac) (hbc : b+c ≤ x+bc) :
    a+b+c ≤ x+ab+ac+bc := by omega

/-- Substituting the ordinary input bills into the last repair square. -/
theorem shrink (n paid errors children : Rat)
    (vol : 8*paid ≤ n) (err : 32*errors ≤ n)
    (size : 4*children ≤ 2*n + 24*errors) :
    16*(children+paid) ≤ 13*n := by grind

end LinearMatroid.SignedSketch
