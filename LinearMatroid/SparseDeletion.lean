import LinearMatroid.StarDeletion

namespace LinearMatroid.SparseDeletion
open StarDeletion

/-- Capped odds with denominator t-z, where t = 1-tau. -/
def odds (t z a : Rat) : Rat :=
  if z < t then min 1 (a*z/(t-z)) else 1

theorem range (t z a : Rat) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    0 ≤ odds t z a ∧ odds t z a ≤ 1 := by
  unfold odds
  split
  · have e : a*z/(t-z)*(t-z) = a*z := Rat.div_mul_cancel (by grind)
    have := Rat.mul_nonneg ha hz
    have pos : 0 ≤ a*z/(t-z) := by
      apply Classical.byContradiction
      intro neg
      have := Rat.mul_pos (show 0 < -(a*z/(t-z)) by grind) (show 0 < t-z by grind)
      grind
    grind
  · grind

theorem uncapped (t z a : Rat) (h : odds t z a < 1) :
    z < t ∧ odds t z a * (t-z) = a*z := by
  unfold odds at *
  split at * <;> grind

theorem cap (t z a : Rat) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    odds t z a * t ≤ (a + odds t z a)*z := by
  by_cases h : z < t
  · have e : a*z/(t-z)*(t-z) = a*z := Rat.div_mul_cancel (by grind)
    have l : odds t z a ≤ a*z/(t-z) := by unfold odds; grind
    have := Rat.mul_le_mul_of_nonneg_right l (show 0 ≤ t-z by grind)
    grind
  · have := Rat.mul_nonneg ha hz
    simp only [odds, ite_eq_right h]
    grind

theorem cover (t x y a b : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (prod : 1 ≤ 4*a*b) (edge : t ≤ x+y) :
    1 ≤ odds t x a + odds t y b := by
  have rx := range t x a hx ha
  have ry := range t y b hy hb
  apply Classical.byContradiction
  intro no
  obtain ⟨sx,ex⟩ := uncapped t x a (by grind)
  obtain ⟨sy,ey⟩ := uncapped t y b (by grind)
  have u := Rat.mul_le_mul_of_nonneg_right (show t-x ≤ y by grind) rx.1
  have v := Rat.mul_le_mul_of_nonneg_right (show t-y ≤ x by grind) ry.1
  have p := Rat.mul_le_mul_of_nonneg_right (show a*x ≤ y*odds t x a by grind) (Rat.mul_nonneg hb hy)
  have q := Rat.mul_le_mul_of_nonneg_right (show b*y ≤ x*odds t y b by grind) (Rat.mul_nonneg hy rx.1)
  have w := Rat.mul_le_mul_of_nonneg_right prod (Rat.mul_nonneg hx hy)
  have r : 4*odds t x a*odds t y b < 1 := by
    have strict := Rat.mul_pos (show 0 < 1-odds t x a-odds t y b by grind) (show 0 < 1+odds t x a+odds t y b by grind)
    have sq : 0 ≤ (odds t x a-odds t y b)^2 := by
      by_cases h : 0 ≤ odds t x a-odds t y b
      · have := Rat.mul_nonneg h h
        grind
      · have m : 0 ≤ odds t y b-odds t x a := by grind
        have := Rat.mul_nonneg m m
        grind
    grind
  have := Rat.mul_pos (show 0 < 1-4*odds t x a*odds t y b by grind)
    (Rat.mul_pos (show 0 < x by grind) (show 0 < y by grind))
  grind

/-- The cost of including a benchmark bit in addition to the rounding. -/
theorem coordinate (tau z a b : Rat) (hz : 0 ≤ z) (ha : 0 ≤ a) (ht : 0 ≤ tau) :
    let l := odds (1-tau) z a
    l+(1-l)*b ≤ (1+a)*b + (a+l)*(z-b) + tau := by
  have := price _ _ _ (range (1-tau) z a hz ha).2 ht (cap (1-tau) z a hz ha)
  grind

theorem direction (a l d : Rat) (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1)
    (hd : a+1 ≤ d) (v : Rat) (bit : v = 0 ∨ v = 1) :
    -4*d ≤ a+l-4*d*v ∧ a+l-4*d*v ≤ 4*d := by rcases bit with rfl | rfl <;> grind

/-- Any slope h paying for both bit values forces this upper bound. -/
theorem necessary (x a l h : Rat) (lo : 0 ≤ x) (hi : x ≤ 1)
    (zero : l ≤ h*x) (one : 1 ≤ 1+a+h*(x-1)) :
    l*(1-x) ≤ a*x := by
  have := Rat.mul_le_mul_of_nonneg_right zero (show 0 ≤ 1-x by grind)
  have := Rat.mul_le_mul_of_nonneg_right one lo
  grind

/-- Test the two endpoints at complementary prices with y = 2 a x. -/
theorem tradeoff (x y a b l m : Rat) (hx : 0 < x) (ha : 0 < a)
    (ratio : y = 2*a*x) (row : l*y ≤ a*x) (col : m*x ≤ b*y)
    (covering : 1 ≤ l+m) : 1 ≤ 4*a*b := by
  subst y
  have small : 2*l ≤ 1 := by
    apply Classical.byContradiction
    intro no
    have := Rat.mul_pos (Rat.mul_pos ha hx) (show 0 < 2*l-1 by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 2*m by grind) (show 0 ≤ x by grind)
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos hx (show 0 < 1-4*a*b by grind)
  grind

end LinearMatroid.SparseDeletion
