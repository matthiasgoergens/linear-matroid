import LinearMatroid.LocalRecord
import LinearMatroid.FaceRounding

namespace LinearMatroid.PaidBox

/-- With lambda = 1+t and d = t/32 the square at rate t/8
costs at most t n / 4 + errors / d. Child volume includes all
exact queries the predictor made. -/
theorem budget (t n q errors repair : Rat)
    (pos : 0 < t) (small : t ≤ 1/10) (nn : 0 ≤ n)
    (en : 0 ≤ errors)
    (paid : errors + (1+t)*q ≤ (1+t/8)*n)
    (square : repair ≤ t*n/4 + errors/2) :
    q + repair ≤ (1-t/4)*n := by
  have h := Rat.mul_le_mul_of_nonneg_right small en
  have tn := Rat.mul_nonneg (Rat.le_of_lt pos) nn
  have z := Rat.mul_le_mul_of_nonneg_left small tn
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 1+t by grind)
  have b := Rat.mul_le_mul_of_nonneg_left square (show 0 ≤ 1+t by grind)
  grind

/-- The normalised local charge inherits the one-sided cost of
lifting certified slice losers. The same proof applies in the dual. -/
theorem filter (m k gain fee tax c f score : Rat)
    (lower : m/2 - 2*c*k + gain*m ≤ score)
    (upper : score ≤ fee*m + tax*f) :
    (1/2+gain-fee)*m ≤ 2*c*k + tax*f := by grind

/-- Combining the two one-sided inequalities requires no loss from
subsets common to the two cuts, and pays the slack twice. -/
theorem envelope (s t u i plus minus lo err : Rat)
    (submod : u+i ≤ s+t)
    (primal : lo*minus ≤ u-s+err)
    (dual : lo*plus ≤ plus+i-s+err) :
    s - 2*err ≤ t + (1-lo)*plus - lo*minus := by grind

/-- The per-coordinate cost of moving from a test set to its minimiser
is submodular in the two bits jointly. -/
def toll (lo : Rat) (a b : Bool) : Rat :=
  if a then (if b then 0 else 1-lo) else (if b then -lo else 0)

theorem uncross (lo : Rat) (h : 2*lo ≤ 1) (a b c d : Bool) :
    toll lo (a && c) (b && d) + toll lo (a || c) (b || d) ≤
      toll lo a b + toll lo c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [toll] <;> grind

/-- A clipped fractional basis is a component of the old one.
Consequently every set has a simultaneous slack guarantee. -/
theorem component (r x y p c : Rat) (mix : x + (c-1)*y = c*p)
    (large : 1 ≤ c) (bound : y ≤ r) : r-x ≤ c*(r-p) := by
  have := Rat.mul_nonneg (show 0 ≤ c-1 by grind) (show 0 ≤ r-y by grind)
  grind

theorem five (m k c fee e : Rat) (size : 0 ≤ m)
    (h : (1/2-fee)*m ≤ 2*c*k+e) (price : c = 11/10)
    (low : fee ≤ 1/20) (cost : 0 ≤ e) : m/5 ≤ k+e := by
  subst c
  have := Rat.mul_le_mul_of_nonneg_right low size
  grind

theorem four (m k t fee e : Rat) (size : 0 ≤ m)
    (h : (1/2+t-fee)*m ≤ 2*(1+t)*k+e)
    (low : 2*fee ≤ t) (pos : 0 ≤ t) (cost : 0 ≤ e) : m/4 ≤ k+e := by
  have := Rat.mul_le_mul_of_nonneg_right low size
  have := Rat.mul_nonneg pos cost
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 2*(1+t) by grind)
  grind

/-- The added normalised cut term in the support decomposition. -/
theorem adaptive (r x y p c z d : Rat) (mix : x+(c-1)*y+z = c*p)
    (large : 1 ≤ c) (bound : y ≤ r) (cut : z ≤ 2*d) :
    r-x ≤ c*(r-p)+2*d := by
  have := Rat.mul_nonneg (show 0 ≤ c-1 by grind) (show 0 ≤ r-y by grind)
  grind

/-- A single greedy pass on ordered copies maximises the number
covered and minimises the number common to all the bases. -/
theorem coverage (n first last missed common u v : Nat)
    (firstHit : first + u = n) (lastHit : last = v)
    (used : missed + first ≤ n) (all : common ≤ last)
    (lower : u ≤ missed) (dual : v ≤ common) :
    missed = u ∧ common = v := by omega

/-- Posterior errors on quantile boundaries can use the same
movement estimate, regardless of the number of boundaries. -/
theorem grid (r start finish before after e₁ e₂ change : Rat)
    (filled : finish = r) (a : before-start ≤ e₁)
    (b : finish-after ≤ e₂) (m : after-before ≤ change) :
    r-start ≤ e₁ + e₂ + change := by grind

end LinearMatroid.PaidBox
