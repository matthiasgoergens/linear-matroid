import LinearMatroid.TrimReplay

/-! Safe rate intervals for the conditional adaptive sampling theorem. -/
namespace LinearMatroid.SteepRates
open MaskBoundary

abbrev d : Rat := 305/1000
abbrev b : Rat := 19/10
abbrev c : Rat := 5/2
abbrev h : Rat := 3/2*d
abbrev u : Rat := (1+h)/(c+1)

def score (p q z g : Rat) := 1-z-p+b*(p*q-d)+p*(g-c*d)

def Post (q z g : Rat) : Prop :=
  1-q+h ≤ g ∨ (z ≤ u ∧ (c*z-h)*(1-q) ≤ (1-z)*(g-h))

theorem band0 (q z g : Rat) (_lo : 0/1000 ≤ q) (hi : q ≤ 436/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (220/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (220/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := Rat.mul_nonneg (show 0 ≤ q-z by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  have := Rat.mul_nonneg (show 0 ≤ 43/100-z by grind) (show 0 ≤ 1-z by grind)
  grind

theorem band1 (q z g : Rat) (lo : 425/1000 ≤ q) (hi : q ≤ 470/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (450/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (450/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-2191/8000)
  have := Rat.mul_nonneg (show 0 ≤ q-425/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem band2 (q z g : Rat) (lo : 466/1000 ≤ q) (hi : q ≤ 493/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (550/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (550/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-45347/200000)
  have := Rat.mul_nonneg (show 0 ≤ q-466/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem band3 (q z g : Rat) (lo : 490/1000 ≤ q) (hi : q ≤ 518/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (625/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (625/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-3103/16000)
  have := Rat.mul_nonneg (show 0 ≤ q-490/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem band4 (q z g : Rat) (lo : 512/1000 ≤ q) (hi : q ≤ 550/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (700/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (700/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-8299/50000)
  have := Rat.mul_nonneg (show 0 ≤ q-512/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem band5 (q z g : Rat) (lo : 540/1000 ≤ q) (hi : q ≤ 610/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (800/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (800/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-2753/20000)
  have := Rat.mul_nonneg (show 0 ≤ q-540/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem band6 (q z g : Rat) (lo : 580/1000 ≤ q) (hi : q ≤ 1000/1000)
    (zq : z ≤ q) (post : Post q z g) :
    2/1000 ≤ score (1000/1000) q z g := by
  rcases post with hu|⟨hz,ch⟩
  · unfold score h b c d at *
    grind
  unfold u h d c at hz
  apply Classical.byContradiction
  intro bad
  have nz : 0 < 1-z := by grind
  have lt := Rat.mul_lt_mul_of_pos_left (show score (1000/1000) q z g < 2/1000 by grind) nz
  unfold score at lt
  unfold h d c at ch
  unfold b c d at lt
  have := sq (z-331/4000)
  have := Rat.mul_nonneg (show 0 ≤ q-580/1000 by grind) (show 0 ≤ 19/10*(1-z)-(5/2*z-3/2*(305/1000)) by grind)
  grind

theorem interpolate (p r q z g w : Rat) (lo : 0 ≤ w) (hi : w ≤ 1)
    (a : 2/1000 ≤ score p q z g) (b' : 2/1000 ≤ score r q z g) :
    2/1000 ≤ score ((1-w)*p+w*r) q z g := by
  have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1-w by grind)
  have := Rat.mul_le_mul_of_nonneg_left b' lo
  unfold score at *
  grind

end LinearMatroid.SteepRates
