import Std

namespace LinearMatroid.ChannelSpread

/-- The row energy e is bounded by the scale a and by the
quadratic variation rate w divided by a. -/
theorem occupation (a v w e : Rat) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (he : 0 ≤ e) (cap : e ≤ a) (energy : a*e ≤ w)
    (diagonal : v*v ≤ w) : (a+v)*(a+v)*e ≤ 4*a*w := by
  have s : 0 ≤ (a-v)*(a-v) := by
    by_cases h : v ≤ a
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have := Rat.mul_nonneg (show 0 ≤ v-a by grind) (show 0 ≤ v-a by grind)
      grind
  have m := Rat.mul_nonneg s he
  have n := Rat.mul_nonneg ha (show 0 ≤ w-a*e by grind)
  have o := Rat.mul_nonneg ha (show 0 ≤ w-v*v by grind)
  have p := Rat.mul_nonneg (Rat.mul_nonneg hv hv) (show 0 ≤ a-e by grind)
  grind

/-- The entropy drop of one bit is weighted by w/v. -/
theorem curvature (v w : Rat) (positive : 0 < v) (diagonal : v*v ≤ w) :
    v ≤ w/v := by
  have a := Rat.div_mul_cancel (a := w) (b := v) (by grind)
  apply Classical.byContradiction
  intro h
  have := Rat.mul_pos positive (show 0 < v-w/v by grind)
  grind

/-- A rare prefix forces both private winners. The common case
uses probability b for each designated winner. -/
theorem fair (p b : Rat) (bias : 2*(1-p)*b = 1-2*p) :
    p + (1-p)*b = 1/2 ∧ 2*(1-p)*(1-b) = 1 ∧
    (1-p) * (4*p*(1-p)*(1-b)*(1-b)) = p := by
  have h : 2*(1-p)*(1-b) = 1 := by grind
  have := congrArg (fun x => p*x*x) h
  grind

/-- Same prefix rank for the private pairs and the single quota. -/
theorem medianRank (k r : Nat) (valid : r ≤ k) :
    min (2*k) (r + min k (2*k-r)) = k+r := by omega

/-- The single-quota version has no low-connectivity macroscopic cut. -/
theorem connected (k x y : Nat) (hx : x ≤ 2*k) (hy : y ≤ 2*k) :
    2*k + min k (min (x+y) (4*k-(x+y))) ≤
      min (2*k) (x + min k y) +
      min (2*k) (2*k-x + min k (2*k-y)) := by omega

end LinearMatroid.ChannelSpread
