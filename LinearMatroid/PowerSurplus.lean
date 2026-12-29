import LinearMatroid.SurplusGame

/-! A changing reference rank fraction for the surplus game. -/
namespace LinearMatroid.PowerSurplus

/-- Global curvature even for a child of density zero. -/
theorem tangent (x r : Rat) (hx : 0 ≤ x) (hr : 0 ≤ r) (n : Nat) :
    r^(n+2) + ((n : Rat)+2)*r^(n+1)*(x-r) +
      ((n : Rat)+1)*r^n*(x-r)*(x-r) ≤ x^(n+2) := by
  induction n with
  | zero => simp only [Rat.pow_succ, Rat.pow_zero]; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih hx
    have sq : 0 ≤ (x-r)*(x-r) := by
      by_cases h : 0 ≤ x-r
      · exact Rat.mul_nonneg h h
      have := Rat.mul_nonneg (show 0 ≤ r-x by grind) (show 0 ≤ r-x by grind)
      grind
    have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    have z := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (show 0 ≤ (n : Rat)+1 by grind) (Rat.pow_nonneg (n := n) hr)) hx) sq
    simp only [Rat.pow_succ, Rat.natCast_add] at a ⊢
    grind

/-- The tangent crosses zero between one half and the parent density. -/
theorem floorBound (r a t v : Rat) (ha : 0 < a) (hv : 0 ≤ v)
    (line : v = a*(r-t)) (low : v + a*(1/2-r) ≤ 0) :
    1/2 ≤ t ∧ t ≤ r := by
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    grind
  · apply Rat.le_of_mul_le_mul_left _ ha
    grind

/-- One child, allowing unused labels. The correction is measured
    relative to the parent rank fraction, including for tiny children. -/
theorem child (m x r a t h v u : Rat) (hm : 0 ≤ m)
    (tangentAt : v = a*(r-t))
    (curve : v + a*(x-r) + h*(x-r)*(x-r) ≤ u) :
    a*(m*x-t*m) + h*m*(x-r)*(x-r) ≤ m*u := by
  have := Rat.mul_le_mul_of_nonneg_left curve hm
  grind

/-- Convert a contraction with exact projected losses to a potential gain. -/
theorem project (n m r x a t v u c rank d : Rat)
    (parent : v = a*(r-t)) (lower : a*(m*x-t*m) ≤ m*u)
    (size : m+c+d = n) (remaining : m*x + rank = n*r) :
    n*v + a*(t*(c+d)-rank) ≤ m*u := by
  grind

/-- Disjoint continuations add, even when a child's terminal potential
    is negative. -/
theorem branch (b k q e c s q' e' c' s' w f a u : Rat)
    (pos : 0 ≤ k) (l : s + k*e + c ≤ b*q) (r : s' + k*e' + c' ≤ b*q')
    (move : u ≤ s+s' - k*f - a) (damage : w ≤ f+e+e') :
    u + k*w + (a+c+c') ≤ b*(q+q') := by
  have := Rat.mul_le_mul_of_nonneg_left damage pos
  grind

/-- Sampling still pays at dual density at most 1/4 - k/b
when one lost rank costs up to k potential units. -/
theorem sample (b k m h q fee : Rat) (hk : 1 ≤ k) (hb : 8*k ≤ b)
    (hm : 0 < m) (small : 4*b*h ≤ (b-4*k)*m)
    (reject : m-2*h ≤ q) (budget : 4*fee ≤ m) (hh : 0 ≤ h) :
    (b+1)*m/2 + fee < (b-k)*q := by
  have := Rat.mul_le_mul_of_nonneg_left reject (show 0 ≤ b-k by grind)
  have := Rat.mul_nonneg (show 0 ≤ k-1 by grind) (show 0 ≤ m by grind)
  have := Rat.mul_nonneg (show 0 ≤ k by grind) hh
  grind

end LinearMatroid.PowerSurplus
