import Std

/-! Splitting rows before eliminating hidden coordinates. -/
namespace LinearMatroid.StarSplit

/-- The gain from splitting a row in two is increasing: for the
same addition the local predecessor set is smaller. -/
theorem penalty (whole whole' part part' other : Int)
    (dr : whole' - whole ≤ part' - part) :
    part + other - whole ≤ part' + other - whole' := by omega

/-- Partial minimisation preserves a nondecreasing difference.
x is the upper minimiser at the large set and y is the lower
minimiser at the small set. The penalty at the meet is ≤ that at x. -/
theorem project (largeHigh smallHigh largeLow smallLow
    x y meet join px pm : Int)
    (optX : largeHigh = x+px) (optY : smallLow = y)
    (tryMeet : smallHigh ≤ meet+pm) (tryJoin : largeLow ≤ join)
    (submod : meet+join ≤ x+y) (mono : pm ≤ px) :
    largeLow-smallLow ≤ largeHigh-smallHigh := by omega

/-- The row restrictions and complementary contractions differ by
twice the usual connectivity for two pieces. -/
theorem gap (a b ab : Int) :
    a+b - ((ab-b)+(ab-a)) = 2*(a+b-ab) := by omega

/-- On an independent visible basis, omitting a subset of elements
unspans one hidden label per fundamental set hit. The dual rank
is the corresponding truncated partition rank. -/
theorem star (size removed fixed hits quota : Nat) :
    (removed : Int) +
      (((size : Int)-removed) + min 0 ((fixed : Int)+hits-quota)) -
      ((size : Int) + min 0 ((fixed : Int)-quota)) =
      (min hits (quota-fixed) : Nat) := by omega

/-- With a basis bracket, only disagreement positions need solving. -/
theorem bracket (lo x hi : Bool) (l : lo = true → x = true)
    (h : x = true → hi = true) :
    ((if lo != x then 1 else 0) : Nat) + (if x != hi then 1 else 0) =
    (if lo != hi then 1 else 0) := by
  cases lo <;> cases x <;> cases hi <;> simp_all

end LinearMatroid.StarSplit
