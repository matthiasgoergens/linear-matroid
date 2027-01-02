import LinearMatroid.MaskBoundary

/-! Price matched sampling when only near-certain filter bits remain. -/
namespace LinearMatroid.DeepVictims
open MaskBoundary

theorem chord (z y e : Rat) (zh : z ≤ 1/2) (hi : y ≤ 1)
    (choice : e = y ∨ e = 1-y) :
    z*(1-y) ≤ (1-z)*e + (if y < z then z-y else 0) := by
  have := Rat.mul_nonneg (show 0 ≤ 1-2*z by grind) (show 0 ≤ 1-y by grind)
  rcases choice with h|h <;> subst e <;> split <;> grind

private theorem floorBound (z q e p u s : Rat)
    (zl : 0 ≤ z) (zh : z ≤ 1/2) (pl : 0 ≤ p)
    (ch : z*(1-q) ≤ (1-z)*e)
    (low : u ≤ 11/10*p*(1-q)) (sqroot : s*s ≤ u) :
    2*s-u ≤ 1-z+11/10*p*e := by
  have := Rat.mul_le_mul_of_nonneg_left ch pl
  have := Rat.mul_le_mul_of_nonneg_left low zl
  have := sq (1-z-s)
  apply Classical.byContradiction
  intro h
  have bad : 1-z+11/10*p*e < 2*s-u := by grind
  have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
  grind

theorem margin (q z e p : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (qh : q ≤ 1)
    (el : 0 ≤ e)
    (rate : (p = 11/10*q ∧ p ≤ 1) ∨ (p = 1 ∧ 1 ≤ 11/10*q))
    (post : (1/2 ≤ z ∧ e = 1-q) ∨ (z ≤ 1/2 ∧ z*(1-q) ≤ (1-z)*e)) :
    1-z-p+187/100*(p*q-289/1000)+11/10*p*(e-289/1000) ≥ 3/10000 := by
  have pl : 0 ≤ p := by grind
  rcases post with ⟨_,eq⟩|⟨zh,ch⟩
  · subst e
    rcases rate with ⟨eq,_⟩|⟨eq,_⟩
    · subst p
      have := sq (q-73/100)
      grind
    · subst p
      grind
  have pay := Rat.mul_nonneg pl el
  have fb := floorBound z q e p
  rcases rate with ⟨eq,ph⟩|⟨eq,_⟩
  · subst p
    have := sq (q-45/100)
    by_cases l : q ≤ 45/100
    · have aux : 121/100*q*(q-e) ≤ q-z := by
        have := Rat.mul_le_mul_of_nonneg_left ch (show 0 ≤ q by grind)
        have := Rat.mul_nonneg (show 0 ≤ 1-z-121/100*q by grind) (show 0 ≤ q-z by grind)
        apply Classical.byContradiction
        intro h
        have bad : q-z < 121/100*q*(q-e) := by grind
        have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
        grind
      have := sq (q-(21/10+121/100*(289/1000))/(2*(187/100*11/10+121/100)))
      grind
    by_cases m : q ≤ 6/10
    · have := Rat.mul_nonneg (show 0 ≤ q-45/100 by grind) (show 0 ≤ 6/10-q by grind)
      have := fb (29/100) (538/1000) zl zh pl ch (by grind) (by grind)
      grind
    have := sq (q-6/10)
    by_cases n : q ≤ 7/10
    · have := Rat.mul_nonneg (show 0 ≤ q-6/10 by grind) (show 0 ≤ 7/10-q by grind)
      have := fb (25/100) (1/2) zl zh pl ch (by grind) (by grind)
      grind
    have := sq (q-7/10)
    by_cases o : q ≤ 8/10
    · have := Rat.mul_nonneg (show 0 ≤ q-7/10 by grind) (show 0 ≤ 8/10-q by grind)
      have := fb (19/100) (43/100) zl zh pl ch (by grind) (by grind)
      grind
    have := sq (q-8/10)
    grind
  · subst p
    grind

/-- Total errors in units of the ground size. The sample, the extra
calls, and all certified losers are counted in the gain. -/
theorem surplus (gain k eta zeta : Rat)
    (h : 3/10000 ≤ gain+187/100*(k-289/1000)+5*zeta+6*eta)
    (e : eta ≤ 1/1000000) (z : zeta ≤ 1/1000000) :
    187/100*(289/1000-k)+1/4000 < gain := by grind

/-- Fourier fourth moment induction with |X| ≤ B for a centred
variance-one two-point variable. -/
theorem fourth (a b c t u : Rat) (third : t*t ≤ c) (four : u ≤ c*c)
    (large : 4 ≤ c) :
    6*a*a*b*b+4*t*a*b*b*b+u*b*b*b*b ≤
      2*c*a*a*b*b+4*c*c*b*b*b*b := by
  have := sq (a*b-t*b*b)
  have := Rat.mul_le_mul_of_nonneg_right third (sq (b*b))
  have := Rat.mul_le_mul_of_nonneg_right four (sq (b*b))
  have := Rat.mul_le_mul_of_nonneg_right large (sq (a*b))
  have := Rat.mul_le_mul_of_nonneg_right (show 4*c ≤ c*c by
    have := Rat.mul_le_mul_of_nonneg_right large (show 0 ≤ c by grind)
    grind) (sq (b*b))
  have := sq (c*b*b)
  have := sq (t*b*b)
  grind

end LinearMatroid.DeepVictims
