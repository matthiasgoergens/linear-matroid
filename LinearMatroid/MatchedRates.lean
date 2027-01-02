import LinearMatroid.MaskBoundary

namespace LinearMatroid.MatchedRates
open MaskBoundary

/-- The term involving u and v disappears after summing by rank
monotonicity. This works also when both outputs hit the upper cap. -/
theorem squeeze (a x y l h u v : Rat)
    (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1-a)
    (uv : v ≤ u) (u1 : u ≤ 1)
    (lower : l = a+11/10*v ∨ l = 1-a)
    (upper : h ≤ a+11/10*u) (lo : x ≤ l) (hi : h ≤ y) :
    a*(y-x) ≤ 11/10*(x*u-y*v) + 2*((l-x)+(y-h)) := by
  rcases lower with h'|h'
  · have := Rat.mul_le_mul_of_nonneg_left upper x0
    have := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind)
      (show 0 ≤ l-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1 by grind)
      (show 0 ≤ y-h by grind)
    subst l
    grind
  · have := Rat.mul_le_mul_of_nonneg_left uv x0
    have := Rat.mul_le_mul_of_nonneg_left (show v ≤ 1 by grind)
      (show 0 ≤ y-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right a1 (show 0 ≤ y-x by grind)
    grind

/-- Optimal coefficient in the elementary one-sided variance induction.
Here d = a-b and w = p/(2-p). -/
theorem boundary (p a d w : Rat) (pl : 0 ≤ p) (ph : p ≤ 1)
    (dl : 0 ≤ d) (dh : d ≤ a) (weight : (2-p)*w = p) :
    2*p*(a*(1-a)) + p*p*d*d ≤ w := by
  have s := sq (1-(2-p)*a)
  have := Rat.mul_nonneg pl s
  have := Rat.mul_nonneg (show 0 ≤ 2-p by grind)
    (Rat.mul_nonneg (sq p) (Rat.mul_nonneg (show 0 ≤ a-d by grind)
      (show 0 ≤ a+d by grind)))
  apply Classical.byContradiction
  intro hn
  have bad : w < 2*p*(a*(1-a)) + p*p*d*d := by grind
  have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 2-p by grind)
  grind

/-- Posterior advantage after disclosing the mask. y is the conditional
probability, q its mean, t the greater of q and its complement. -/
theorem excess (q y : Rat) (_ql : 0 ≤ q) (_qh : q ≤ 1)
    (yl : 0 ≤ y) (_yh : y ≤ 1) (half : 1/2 ≤ q) :
    q * (if y < 1/2 then 1-2*y else 0) ≤ (if y < q then q-y else 0) := by
  have := Rat.mul_le_mul_of_nonneg_right half yl
  split <;> split <;> grind

/-- Coefficient used in the weighted Cauchy bound. -/
theorem ratio (q t : Rat) (upper : q ≤ t) (half : 1/2 ≤ t) :
    11/10*q ≤ 11/5*t*t := by
  have := Rat.mul_le_mul_of_nonneg_right half (show 0 ≤ t by grind)
  grind

/-- Uniform pointwise margin. The penalty term is cleared by 2-p. -/
theorem margin (q p d : Rat) (_ql : 0 ≤ q) (qh : q ≤ 1)
    (rate : (p = 11/10*q ∧ p ≤ 1) ∨ (p = 1 ∧ 1 ≤ 11/10*q))
    (gap : (q ≤ 1/2 ∧ d = 1/2-q) ∨ (1/2 ≤ q ∧ d = q-1/2)) :
    352/1000 * q*p*(1-p) ≤ (2-p) *
      (1-q-187/100*(273/1000)-1/2000 +
        p*(187/100*q-1+4/5*(227/1000-d))) := by
  rcases rate with ⟨r,s⟩|⟨r,s⟩
  · subst p
    rcases gap with ⟨a,b⟩|⟨a,b⟩
    · subst d
      have := Rat.mul_nonneg (sq (q-4123/10000)) (show 0 ≤ 1/2-q by grind)
      have := sq (q-4123/10000)
      have := sq (q-4123/10000-15801367/20000000000)
      grind
    · subst d
      have := Rat.mul_nonneg (sq (q-6276/10000)) (show 0 ≤ 1-q by grind)
      have := sq (q-6276/10000)
      have := sq (q-6276/10000-244267792/10000000000000)
      grind
  · subst p
    grind

end LinearMatroid.MatchedRates
