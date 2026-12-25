import Std

namespace LinearMatroid.SqrtBarrier

/-- Comparing a label with a pivot at quantile t. The label wins
exactly when its quantile is below q. Multiplying the gap between
the two posterior win probabilities by t(1-t) gives the smaller of
q(1-t) and (1-q)t. The two cases are q below and above the pivot. -/
theorem pivot (q t : Rat) :
    (q ≤ t → q*(1-t) - (q-q)*t = q*(1-t) ∧ q*(1-t) ≤ (1-q)*t) ∧
    (t ≤ q → t*(1-t) - (q-t)*t = (1-q)*t ∧ (1-q)*t ≤ q*(1-t)) := by
  constructor <;> intro h <;> constructor <;> grind

/-- At the median pivot the gap dominates twice the threshold
variance, pointwise in the threshold quantile. -/
theorem median (q : Rat) (lo : 0 ≤ q) (hi : q ≤ 1) :
    q*(1-q) ≤ q ∧ q*(1-q) ≤ 1-q := by
  have h := Rat.mul_nonneg lo lo
  have h' := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ 1-q by grind)
  constructor <;> grind

/-- Arithmetic and geometric means, as used for the stall. -/
theorem amgm (x y : Rat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  have h : 0 ≤ (x-y)*(x-y) := by
    rcases (Rat.le_total : 0 ≤ x-y ∨ x-y ≤ 0) with p | p
    · exact Rat.mul_nonneg p p
    · have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y-x by grind)
      grind
  grind

/-- In a stall we gain d levels of depth, each worth a, and at least
h removed labels with 2dh = F in units of n. The squared saving is
at least 2aF whatever the depth. -/
theorem stall (d a F h : Rat) (harvest : 2*(d*h) = F) :
    2*(a*F) ≤ (d*a+h)*(d*a+h) := by
  have := amgm (d*a) h
  grind

/-- Harvesting d levels with exclusion. If every level returns at
least a c-fraction of its entropy beyond twice the labels taken so
far, then the total U satisfies the summed inequality, hence
U(1+2cd) ≥ cE. Here E is the total entropy. -/
theorem harvest (U c d E : Rat) (summed : c*(E-2*(d*U)) ≤ U) :
    c*E ≤ U*(1+2*(c*d)) := by
  grind

/-- Slack passes winner density from the upper to the lower half.
With R winners on m labels split evenly and slack s, the lower half
has R/2+s and the upper half R/2-s. In units of 1/m the two child
densities differ from the parent by 2s on either side. -/
theorem density (R s lower upper : Rat)
    (low : lower = R/2+s) (total : lower+upper = R) :
    2*lower - R = 2*s ∧ R - 2*upper = 2*s := by
  constructor <;> grind

/-- Entropy against deviation mass. A label that deviates with
probability a at each of k levels has deviation mass ka. If each
deviation moves a squared win probability by at most v, the variance
gained is at most kav, while the entropy bill is ka times the number
of bits B per deviation. The bill exceeds B/v times the gain. -/
theorem bill (k a v B gain : Rat) (hB : 0 ≤ B)
    (bound : gain ≤ k*a*v) : B*gain ≤ (k*a*B)*v := by
  have := Rat.mul_nonneg hB (show 0 ≤ k*a*v-gain by grind)
  grind

end LinearMatroid.SqrtBarrier
