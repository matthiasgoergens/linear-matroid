import Std

namespace LinearMatroid.ChannelSplit

/-- d is disagreement, x is the absolute marginal difference. -/
theorem separation (d x a : Rat) (hx : 0 ≤ x) (hd : x ≤ d)
    (ha : 0 ≤ a) (away : x ≤ 1-a) :
    (d ≤ 1/2 → d ≤ 2*(d-x*x)) ∧
    (1/2 ≤ d → a ≤ 2*(d-x*x)) := by
  have h := Rat.mul_nonneg hx (show 0 ≤ d-x by grind)
  have h' := Rat.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ 1-a-x by grind)
  constructor
  · intro small
    have := Rat.mul_nonneg hx (show 0 ≤ 1-2*d by grind)
    grind
  · intro large
    have := Rat.mul_nonneg ha (show 0 ≤ 2*d-1 by grind)
    grind

/-- Each close neighbour uses a definite amount of squared covariance. -/
theorem neighbour (a v c : Rat) (ha : 0 ≤ a) (var : a ≤ 4*v)
    (gap : 8*(v-c) ≤ a) : a*a ≤ 64*(c*c) := by
  have := Rat.mul_nonneg (show 0 ≤ 8*c-a by grind) (show 0 ≤ 8*c+a by grind)
  grind

/-- Stability near a threshold, with x and y the two square roots. -/
theorem threshold (γ x y z : Rat) (nonneg : 0 ≤ z ∧ 0 ≤ x ∧ 0 ≤ y)
    (small : 0 ≤ γ) (move : 10*(x-y) ≤ γ*z ∧ 10*(y-x) ≤ γ*z)
    (near : x+y ≤ 5*z) :
    2*(x*x-y*y) ≤ γ*z*z ∧ 2*(y*y-x*x) ≤ γ*z*z := by
  have h := Rat.mul_nonneg small nonneg.1
  have h1 := Rat.mul_nonneg (show 0 ≤ γ*z-10*(x-y) by grind)
    (show 0 ≤ x+y by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ γ*z-10*(y-x) by grind)
    (show 0 ≤ x+y by grind)
  have h3 := Rat.mul_nonneg h (show 0 ≤ 5*z-(x+y) by grind)
  grind

/-- Clearing the factors in the squared signal bound. -/
theorem signal (B g T h V : Rat) (pos : 0 < B) (hv : 0 ≤ V)
    (budget : B^13*g ≤ T) (time : T ≤ B*h*V) :
    V*g*B^12 ≤ V*V*h := by
  rw [Rat.pow_succ B 12] at budget
  have step : g*B^12 ≤ h*V := by
    by_cases h' : g*B^12 ≤ h*V
    · exact h'
    have := Rat.mul_pos pos (show 0 < g*B^12-h*V by grind)
    grind
  have := Rat.mul_nonneg hv (show 0 ≤ h*V-g*B^12 by grind)
  grind

end LinearMatroid.ChannelSplit
