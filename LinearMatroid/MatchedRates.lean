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

open Posterior

/-- Zero slice of the product induction. z is the mass of the union
of the old boundary and the newly pivotal event of probability d. -/
theorem zeroSlice (p a d w u v z : Rat) (pl : 0 ≤ p) (ph : p ≤ 1)
    (dl : 0 ≤ d) (dh : d ≤ a) (weight : (2-p)*w = p)
    (wl : 0 ≤ w) (ul : 0 ≤ u) (old : var a * var a ≤ v*u)
    (vz : v ≤ z) (dz : d ≤ z) :
    (var a+p*d*d)*(var a+p*d*d) ≤ z*(u+w*d) := by
  have := Rat.mul_le_mul_of_nonneg_right (boundary p a d w pl ph dl dh weight) (sq d)
  have := Rat.mul_le_mul_of_nonneg_right vz ul
  have := Rat.mul_le_mul_of_nonneg_right dz (Rat.mul_nonneg wl dl)
  unfold var at *
  grind

/-- Young's inequality in the form needed after the mask is disclosed.
x bounds the weighted gain in excess of the marginal bias, after
removing the contribution of the rate error. -/
theorem pay (x W A : Rat) (hw : 0 ≤ W) (ha : 0 ≤ A)
    (cs : x*x ≤ 11/5*W*A) : 4/5*x ≤ W+352/1000*A := by
  have := sq (W-352/1000*A)
  apply Classical.byContradiction
  intro hn
  have h : W+352/1000*A < 4/5*x := by grind
  have := Rat.mul_pos (show 0 < 4/5*x-(W+352/1000*A) by grind)
    (show 0 < 4/5*x+(W+352/1000*A) by grind)
  grind

/-- Combine expectations. All counts are means over the preparation
and the fresh product sample. P is sample size, Q is survivor count,
R is sample rank, D is weighted bias, B is disclosed advantage.
The two errors (replay and rate matching) are budgeted separately. -/
theorem surplus (n k P Q R D B W A delta err : Rat)
    (size : 0 ≤ n) (rank : R ≤ k)
    (rates : delta ≤ n/100000) (replay : err ≤ n/100000)
    (predict : 227/1000*P-err ≤ B)
    (disclose : 4/5*(B-D-2*delta) ≤ W+352/1000*A)
    (pointwise : (187/100*(273/1000)+1/2000)*n ≤
      n-Q-P+187/100*R+4/5*(227/1000*P-D)-352/1000*A+5*delta) :
    187/100*(273/1000*n-k)+n/4000+n/10000 ≤ n-Q-P+W := by
  grind

private theorem support (x u v t : Rat) (ul : 0 ≤ u) (vl : 0 ≤ v)
    (bound : x*x ≤ u*v) : 2*t*x ≤ u+t*t*v := by
  have := Rat.mul_nonneg (sq t) vl
  have := Rat.mul_le_mul_of_nonneg_left bound (sq (2*t))
  have := sq (u-t*t*v)
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_pos (show 0 < 2*t*x-(u+t*t*v) by grind)
    (show 0 < 2*t*x+(u+t*t*v) by grind)
  grind

private theorem unsupport (x u v : Rat) (vl : 0 ≤ v)
    (h : ∀ t : Rat, 2*t*x ≤ u+t*t*v) : x*x ≤ u*v := by
  by_cases hz : v = 0
  · subst v
    by_cases hx : x = 0
    · grind
    have := h ((u+1)/x)
    have e : (u+1)/x*x = u+1 := Rat.div_mul_cancel hx
    have := h 0
    grind
  have e : x/v*v = x := Rat.div_mul_cancel hz
  have := Rat.mul_le_mul_of_nonneg_right (h (x/v)) vl
  have := congrArg (fun z => z*z) e
  have := congrArg (fun z => z*x) e
  grind

/-- Mix the slice estimates, paying the between-slice variance
on the zero slice. Works with different rates at each level. -/
theorem mixSlices (p a b u v w z : Rat) (pl : 0 ≤ p) (ph : p ≤ 1)
    (ul : 0 ≤ u) (vl : 0 ≤ v) (wl : 0 ≤ w) (zl : 0 ≤ z)
    (zero : (var a+p*(a-b)*(a-b))*(var a+p*(a-b)*(a-b)) ≤ u*v)
    (one : var b*var b ≤ w*z) :
    var (mix p a b)*var (mix p a b) ≤ mix p u w * mix p v z := by
  apply unsupport
  · have := combine p 0 0 v z pl ph vl zl
    unfold mix at *
    grind
  intro t
  have := combine _ _ _ _ _ pl ph (support _ _ _ t ul vl zero) (support _ _ _ t wl zl one)
  unfold var mix at *
  grind

/-- Summary of a decreasing Boolean decision on independent coins.
The fields are its mean, expected boundary weight and probability of
a nonempty boundary. We allow any union mass z covering both events,
so a construction from a concrete Boolean cube need only give lower
bounds on that union. -/
inductive Slice : Rat → Rat → Rat → Prop
  | leaf (b : Rat) (bit : b = 0 ∨ b = 1) : Slice b 0 0
  | fork {a b u v s t : Rat} (p w z : Rat)
      (left : Slice a u v) (right : Slice b s t)
      (pl : 0 ≤ p) (ph : p ≤ 1) (wl : 0 ≤ w) (weight : (2-p)*w = p)
      (down : b ≤ a) (old : v ≤ z) (new : a-b ≤ z) :
      Slice (mix p a b) (mix p (u+w*(a-b)) s) (mix p z t)

private theorem mixPos {p x y : Rat} (pl : 0 ≤ p) (ph : p ≤ 1)
    (xl : 0 ≤ x) (yl : 0 ≤ y) : 0 ≤ mix p x y := by
  have := combine p 0 0 x y pl ph xl yl
  unfold mix at *
  grind

theorem victimBound {a u v : Rat} (tree : Slice a u v) :
    0 ≤ a ∧ 0 ≤ u ∧ 0 ≤ v ∧ var a*var a ≤ u*v := by
  induction tree with
  | leaf b bit => unfold var; grind
  | @fork a b u v s t p w z _ _ pl ph wl weight down old new ih jh =>
    obtain ⟨al,ul,vl,h⟩ := ih
    obtain ⟨bl,sl,tl,g⟩ := jh
    have dl : 0 ≤ a-b := by grind
    have left := zeroSlice p a (a-b) w u v z pl ph dl (by grind)
      weight wl ul (by grind) old new
    have pos : 0 ≤ u+w*(a-b) := by have := Rat.mul_nonneg wl dl; grind
    have zl : 0 ≤ z := by grind
    exact ⟨mixPos pl ph al bl, mixPos pl ph pos sl, mixPos pl ph zl tl,
      mixSlices _ _ _ _ _ _ _ pl ph pos zl sl tl (by grind) g⟩

end LinearMatroid.MatchedRates
