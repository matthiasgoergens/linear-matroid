import LinearMatroid.TwoSlopes

/-! A union rank charge and the local inequalities for its grid certificate. -/
namespace LinearMatroid.UnionRates
open MaskBoundary

def charge (p q r v : Rat) := p*q+r*v-2*max p r*min q v

theorem sandwich (p q r v u : Rat) (pl : 0 ≤ p) (rl : 0 ≤ r)
    (uq : u ≤ q) (uv : u ≤ v) :
    TwoSlopes.debit p q r v ≤ charge p q r v ∧
    charge p q r v ≤ p*q+r*v-2*max p r*u := by
  refine ⟨TwoSlopes.transfer p q r v (min q v) pl rl (by grind) (by grind), ?_⟩
  have := Rat.mul_nonneg (show 0 ≤ max p r by grind) (show 0 ≤ min q v-u by grind)
  unfold charge
  grind

theorem square (t q v : Rat) (tl : 0 ≤ t) :
    charge (t*q) q (t*v) v = t*(q-v)*(q-v) := by
  unfold charge
  by_cases h : q ≤ v
  · have := Rat.mul_le_mul_of_nonneg_left h tl
    rw [show max (t*q) (t*v) = t*v by grind, show min q v = q by grind]
    grind
  have := Rat.mul_le_mul_of_nonneg_left (show v ≤ q by grind) tl
  rw [show max (t*q) (t*v) = t*q by grind, show min q v = v by grind]
  grind

-- For q <= v the hypotheses say P is nondecreasing, P(x)/x
-- nonincreasing and P(v) >= a*v. No differentiability is needed.
theorem ordered (p q r v a : Rat) (ql : 0 ≤ q) (qv : q ≤ v)
    (pr : p ≤ r) (ratio : r*q ≤ p*v) (floor : a*v ≤ r) :
    a*(q-v)*(q-v) ≤ charge p q r v := by
  unfold charge
  rw [show max p r = r by grind, show min q v = q by grind]
  by_cases h : 0 < v
  · have := Rat.mul_le_mul_of_nonneg_right ratio ql
    have := Rat.mul_le_mul_of_nonneg_right floor (sq (q-v))
    by_cases bad : p*q+r*v-2*r*q < a*(q-v)*(q-v)
    · have := Rat.mul_lt_mul_of_pos_left bad h
      grind
    grind
  have : v = 0 := by grind
  have : q = 0 := by grind
  grind

theorem clipped (t q v a : Rat) (ql : 0 ≤ q) (qv : q ≤ v) (vh : v ≤ 1)
    (al : 0 ≤ a) (at' : a ≤ t) (ah : a ≤ 1) :
    a*(q-v)*(q-v) ≤ charge (min 1 (t*q)) q (min 1 (t*v)) v := by
  have vl : 0 ≤ v := by grind
  have := Rat.mul_le_mul_of_nonneg_left qv (show 0 ≤ t by grind)
  have := Rat.mul_le_mul_of_nonneg_right at' vl
  have := Rat.mul_le_mul_of_nonneg_right ah vl
  have := Rat.mul_le_mul_of_nonneg_right (show min 1 (t*v) ≤ t*v by grind) ql
  have := Rat.mul_le_mul_of_nonneg_right (show min 1 (t*v) ≤ 1 by grind) ql
  apply ordered _ _ _ _ _ ql qv (by grind) _ (by grind)
  by_cases h : t*q ≤ 1
  · rw [show min 1 (t*q) = t*q by grind]
    grind
  rw [show min 1 (t*q) = 1 by grind]
  grind

-- Write u=(x-z)/(1-z), y=1-u. This eliminates z from the chord.
theorem chord (x z u a h G : Rat) (zh : z < 1) (ux : u*(1-z) = x-z)
    (ch : (a*z-h)*(1-x) ≤ (1-z)*(G-h)) :
    a*x-(a-h)*u ≤ G ∧ (x-z)*(1-u) = (1-x)*u := by
  constructor
  · by_cases bad : G < a*x-(a-h)*u
    · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
      have := congrArg (fun t => (a-h)*t) ux
      grind
    grind
  grind

theorem rootBound (A B u y W R : Rat) (yp : 0 < y) (yy : y = 1-u)
    (wy : W*y = A*u) (bp : 0 < B) (rr : R*R ≤ A*B) :
    2*R-A-B ≤ W-B*u := by
  have := sq (B*y-R)
  have := congrArg (fun t => B*t) wy
  by_cases bad : W-B*u < 2*R-A-B
  · have := Rat.mul_lt_mul_of_pos_left bad (Rat.mul_pos bp yp)
    subst y
    grind
  grind

-- Two endpoint rounding. The linear part cancels exactly.
theorem interpolation (a b c l r t K : Rat) (ak : a ≤ K) (tl : 0 ≤ t) (th : t ≤ 1)
    (kl : 0 ≤ K) :
    let f := fun x => a*x*x+b*x+c
    (1-t)*f l+t*f r ≤ f ((1-t)*l+t*r)+K*(r-l)*(r-l)/4 := by
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ K-a by grind)
    (Rat.mul_nonneg tl (show 0 ≤ 1-t by grind))) (sq (r-l))
  have := Rat.mul_nonneg kl (sq ((1-2*t)*(r-l)))
  dsimp
  grind

-- The cross term benefits from rounding in the same direction.
theorem cross (l r x y t : Rat) (lr : l ≤ r) (xy : x ≤ y)
    (tl : 0 ≤ t) (th : t ≤ 1) :
    ((1-t)*l+t*r)*((1-t)*x+t*y) ≤ (1-t)*l*x+t*r*y := by
  have := Rat.mul_nonneg (Rat.mul_nonneg tl (show 0 ≤ 1-t by grind))
    (Rat.mul_nonneg (show 0 ≤ r-l by grind) (show 0 ≤ y-x by grind))
  grind

theorem squeeze (m a x y l h u v : Rat) (slope : 0 ≤ m ∧ m ≤ 3/2)
    (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1-a)
    (uv : v ≤ u) (u1 : u ≤ 1)
    (lower : l = a+m*v ∨ l = 1-a)
    (upper : h ≤ a+m*u) (lo : x ≤ l) (hi : h ≤ y) :
    a*(y-x) ≤ m*(x*u-y*v) + 2*((l-x)+(y-h)) := by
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
    have hh : -(y-x) ≤ x*u-y*v := by grind
    have := Rat.mul_le_mul_of_nonneg_left hh slope.1
    have := Rat.mul_le_mul_of_nonneg_right slope.2 (show 0 ≤ y-x by grind)
    grind

theorem depth :
    let b : Rat := 18543993/10000000
    (22896579/10000000-9537562/10000000)/b ≤ 85/100 ∧
    (25714021/10000000-10084774/10000000)/b ≤ 85/100 ∧
    (85/100 : Rat)^70*(b*299/1000) ≤ 1/100000 ∧
    (1/5000 : Rat)-7/(4*150*150) > 12/100000 := by decide +kernel

end LinearMatroid.UnionRates
