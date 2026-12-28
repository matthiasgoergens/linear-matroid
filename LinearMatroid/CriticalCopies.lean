import LinearMatroid.CriticalDensity
import LinearMatroid.HalfElimination

/-! Transfer an easy density predictor on a fixed number of copies.
    The selected layer is uniform, so we account for the sum of scores. -/
namespace LinearMatroid.CriticalCopies

theorem liftScore (shots bad extra errors : Rat)
    (cover : errors ≤ bad + extra) :
    shots - 24*bad ≤ shots - 24*errors + 24*extra := by grind

theorem layers (a : List (Rat × Rat)) (K : Rat) :
    (a.map fun p => p.1 - K*p.2).sum =
      (a.map Prod.fst).sum - K*(a.map Prod.snd).sum := by
  induction a with
  | nil => simp; grind
  | cons p a ih => simp only [List.map_cons,List.sum_cons,ih]; grind

/-- With one reserved copy per label, the exterior has twice the
    original rank minus the reservation, up to the unpaired labels. -/
theorem exterior (n r b s w h t : Rat)
    (partition : n = b + s) (rank : 2*r ≤ w + s + h) :
    (2*t - 1)*s ≤ (w - t*(2*b)) + 2*(t*n - r) + h := by
  have eq := congrArg (fun z => 2*t*z) partition
  grind

/-- A low reservation rate increases the density of the residual instance. -/
theorem reserve (n r b s w h t q c : Rat)
    (partition : n = b+s) (rank : q*r ≤ w + c + h) :
    q*t*s - c ≤ (w - t*(q*b)) + q*(t*n - r) + h := by
  have eq := congrArg (fun z => q*t*z) partition
  grind

end LinearMatroid.CriticalCopies

namespace LinearMatroid.CriticalCopies

/-- For nested exterior prefixes, intersect and unite the two hidden minimisers.
    r10 and r01 are their original ranks. r00 and r11 are the corners.
    The penalty on T minus U can only increase. -/
theorem monotone (r00 r01 r10 r11 zT zI wU wJ lo hi : Rat)
    (sub : r00 + r11 ≤ r10 + r01)
    (prices : zT - zI ≤ wJ - wU)
    (low : lo ≤ r00 - zI) (high : hi ≤ r11 - wJ) :
    hi - (r01 - wU) ≤ (r10 - zT) - lo := by grind

/-- Upper representatives of the hidden labels pay at most the deficit
    of the complementary vector in the dual rank inequalities. -/
theorem shortage (r rB dual nU zU zS deficit : Rat)
    (identity : dual = nU + rB - r)
    (slack : nU - zU - dual ≤ deficit) :
    r - zS - deficit ≤ rB - (zS - zU) := by grind

theorem tight (r inside outside f : Rat) (lower : outside ≤ f)
    (feasible : f ≤ r - inside) (filled : inside + outside = r) :
    f = outside := by grind

end LinearMatroid.CriticalCopies
