import LinearMatroid.TrimReplay

/-! Sample savings from recursively certifying the reversed dual pool. -/
namespace LinearMatroid.PoolFeedback
open MaskBoundary

abbrev d : Rat := 295/1000
abbrev b : Rat := 186/100
abbrev c : Rat := 22/10
abbrev t : Rat := 116/100
abbrev l : Rat := 1148/1000
abbrev e : Rat := 1052/1000
abbrev h : Rat := l*d
abbrev u : Rat := (e+h)/(c+e)

theorem overlap (y A B : Rat) (a0 : 0 ≤ A) (a1 : A ≤ 1)
    (b0 : 0 ≤ B) (b1 : B ≤ 1) :
    min (c*y) (e*(1-y)+h) + c*u*(A+B-1) ≤ A*c*y + B*(e*(1-y)+h) := by
  by_cases hy : y ≤ u
  · have := Rat.mul_nonneg (show 0 ≤ 1-A by grind) (show 0 ≤ u-y by grind)
    have := Rat.mul_nonneg b0 (show 0 ≤ u-y by grind)
    unfold u h l d e c at *
    grind
  have := Rat.mul_nonneg (show 0 ≤ 1-B by grind) (show 0 ≤ y-u by grind)
  have := Rat.mul_nonneg a0 (show 0 ≤ y-u by grind)
  unfold u h l d e c at *
  grind

theorem penalty (q z g : Rat) (zl : 0 ≤ z) (zh : z ≤ 43/100) (zq : z ≤ q)
    (ch : (c*z-h)*(1-q) ≤ (1-z)*(g-h)) :
    let loss := t*q*(c*q-g)-(q-z)
    (q ≤ 315/1000 → loss ≤ 0) ∧
    loss ≤ 44/10*(q-315/1000)*(q-315/1000) := by
  intro loss
  have hq := Rat.mul_le_mul_of_nonneg_left ch (show 0 ≤ q by grind)
  have s := sq (31591544/10000000*(q-315/1000)-2*(q-z))
  have sd := sq (q-z)
  have ss := sq (q-315/1000)
  have bound : (1-z)*loss ≤ (31591544/10000000*q-1-(q-z))*(q-z) := by
    unfold loss t
    unfold h l d c at *
    grind
  constructor
  · intro le
    have := Rat.mul_nonneg (show 0 ≤ 315/1000-q by grind) (show 0 ≤ q-z by grind)
    by_cases bad : 0 < loss
    · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
      grind
    grind
  · apply Classical.byContradiction
    intro hn
    have bad : 44/10*(q-315/1000)*(q-315/1000) < loss := by grind
    have := Rat.mul_le_mul_of_nonneg_right (show 57/100 ≤ 1-z by grind) ss
    have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind

theorem margin (q z g p : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (qh : q ≤ 1)
    (rate : (p = t*q ∧ p ≤ 1) ∨ (p = 1 ∧ 1 ≤ t*q))
    (post : e*(1-q)+h ≤ g ∨
            (z ≤ u ∧ (c*z-h)*(1-q) ≤ (1-z)*(g-h))) :
    1-z-p+b*(p*q-d)+p*(g-c*d) ≥ 7/10000 := by
  have pl : 0 ≤ p := by unfold t at *; grind
  rcases post with hi|⟨zh,ch⟩
  · have := Rat.mul_le_mul_of_nonneg_left hi pl
    unfold h l e b c t d at *
    rcases rate with ⟨eq,_⟩|⟨eq,_⟩
    · subst p
      have := sq (q-69332/100000)
      grind
    · subst p
      grind
  have zs : z ≤ 43/100 := by unfold u h l d c e at zh; grind
  have hp := penalty q z g zl zs zq ch
  unfold h l b c t d at *
  rcases rate with ⟨eq,_⟩|⟨eq,_⟩
  · subst p
    by_cases le : q ≤ 315/1000
    · have := hp.1 le
      have := sq (q-30924/100000)
      grind
    have := sq (q-315/1000)
    grind
  subst p
  have := Rat.mul_nonneg zl (show 0 ≤ 1-q by grind)
  by_cases bad : g < 1/5
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind
  grind

/-- Twenty nested levels absorb the initial deficit. -/
theorem depth : (l/b)^20 * (b*d) ≤ (1/10000 : Rat) := by decide +kernel

theorem contraction (N r k gain : Rat) (size : N ≤ 4*r) (rank : k ≤ d*r)
    (cert : b*(d*r-k) + r/2000 ≤ gain) :
    N-gain ≤ (1-1/8000)*N := by
  unfold b d at *
  grind

end LinearMatroid.PoolFeedback
