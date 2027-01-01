import LinearMatroid.RadiusSchedule

/-! Algebra for the logarithmic corrections to the square schedule.
Analytic estimates and the divergence test are in LOG_SCHEDULE.md. -/
namespace LinearMatroid.LogSchedule

/-- Exact zero-slack dyadic schedule with varying step size. -/
theorem budget (x z d : Nat) (hz : x ≤ z) :
    RadiusSchedule.Fits d x z (z-x+2) (x+2*(z-x)+2*d+4) := by
  unfold RadiusSchedule.Fits
  omega

/-- Twice the derivative of x plus the tree overhead, after
subtracting 4u. Here w is the excess in u/d and v = d w'(d). -/
theorem excess (d w v : Rat) :
    2*(d*(1+w))*(1+w+v) + 2*d - 4*(d*(1+w)) =
      2*d*(w*w+v) + 2*d*w*v := by grind

/-- S is twice the old profile, D its log-time derivative,
Q the sum of squares. The next reciprocal product r has
derivative -r(S+r). -/
theorem profile (S D Q r : Rat) (h : 2*D + S*S = -Q) :
    2*(D-r*(S+r)) + (S+r)*(S+r) = -(Q+r*r) := by grind

/-- From the volume inequality to a bound on one normalised step.
Already multiplied through by d, to avoid divisions. -/
theorem drift (d u v w b loss err : Rat) (old : u = d*(1+w))
    (new : v = (d+1)*(1+b))
    (cap : v*v-u*u+2*d ≤ 4*u-u*loss+err) :
    2*u*(d+1)*(b-w) ≤ -2*d*w*w-u*loss+err := by
  have sq : 0 ≤ (v-u)*(v-u) := by
    by_cases h : v ≤ u
    · have := Rat.mul_nonneg (show 0 ≤ u-v by grind) (show 0 ≤ u-v by grind)
      grind
    · exact Rat.mul_nonneg (by grind) (by grind)
  subst v; subst u; grind

/-- Subtract the critical profile and multiply by its integrating
factor. V and D are log-time derivatives of w and S. -/
theorem cancel (w S V D Q h : Rat) (profileEq : 2*D + S*S = -Q)
    (driftEq : 4*V ≤ -4*w*w-Q-h) :
    4*V - 2*D + 2*S*(2*w-S) ≤ -(2*w-S)*(2*w-S)-h := by grind

/-- Reciprocal decrease in the final negative phase. p = 1/x,
q = 1/y, where x and y are consecutive positive magnitudes. -/
theorem reciprocal (x y p q t : Rat) (step : x + t*x*x ≤ y)
    (small : t*x ≤ 1) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (ip : p*x = 1) (iq : q*y = 1) : 2*q+t ≤ 2*p := by
  have h : 2*x ≤ (2-t*x)*y := by
    have := Rat.mul_le_mul_of_nonneg_left step (show 0 ≤ 2-t*x by grind)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg ht (show 0 ≤ x by grind)) (show 0 ≤ x by grind))
      (show 0 ≤ 1-t*x by grind)
    grind
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (show 0 < 2*q+t-2*p by grind) (Rat.mul_pos hx hy)
  have := congrArg (fun z : Rat => z*x) iq
  have := congrArg (fun z : Rat => z*y) ip
  grind

end LinearMatroid.LogSchedule
