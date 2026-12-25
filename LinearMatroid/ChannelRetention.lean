import Std

namespace LinearMatroid.ChannelRetention

/-- When the posterior variance v=p(1-p) exceeds the cutoff t,
the curvature of regularised entropy is at least 1/(3v). -/
theorem curvature (p t : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (ht : 0 < t) (hv : t ≤ p*(1-p)) :
    (1/(p+t) + 1/(1-p+t)) * (p*(1-p)) ≥ 1/3 := by
  have a := Rat.div_mul_cancel (a := 1) (b := p+t) (by grind)
  have b := Rat.div_mul_cancel (a := 1) (b := 1-p+t) (by grind)
  have c := congrArg (fun x => x*(1-p+t)) a
  have d := congrArg (fun x => x*(p+t)) b
  have e := Rat.mul_nonneg hp (show 0 ≤ 1-p by grind)
  have f := Rat.mul_nonneg (show 0 ≤ t by grind) e
  have sq := Rat.mul_nonneg hp hp
  have g := Rat.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ 1-t by grind)
  have v := congrArg (fun x => x*(p*(1-p)))
    (show (1/(p+t) + 1/(1-p+t))*((p+t)*(1-p+t)) = 1+2*t by grind)
  apply Classical.byContradiction
  intro h
  have w := Rat.mul_pos (show 0 < (p+t)*(1-p+t) from
    Rat.mul_pos (by grind) (by grind)) (show 0 < 1/3 -
      (1/(p+t) + 1/(1-p+t)) * (p*(1-p)) by grind)
  grind

/-- Combine the two positive lower bounds on counts, after
rescaling by their common constant. -/
theorem combine (u p q : Rat) (pos : 0 ≤ p) (a : p ≤ u) (b : q ≤ u) :
    p*q ≤ u*u := by
  have c := Rat.mul_nonneg pos (show 0 ≤ u-q by grind)
  have d := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ u-p by grind)
  grind

end LinearMatroid.ChannelRetention
