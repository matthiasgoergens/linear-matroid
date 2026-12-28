import LinearMatroid.FeedbackSquare

/-! Joint edits of a mixed minor. High and low sampled surprises have
exactly opposite coefficients in the comparison charge. -/
namespace LinearMatroid.SignedSquare

/-- One insertion contributes its own bit e and changes at most e
other bits. h,l are changes excluding the inserted label. -/
theorem signed (e h l : Rat) (up : h-l ≤ e) (down : l-h ≤ e) :
    0 ≤ e+h-l ∧ h-(l+e) ≤ 0 := by grind

theorem low (u v : Rat) (lo : 0 ≤ u) (mono : u ≤ v) :
    let y := (171/224)*(1/9)*u + (53/224)*(1/9+8/9*(91/106))*v
    let b := (171*u+53*v)/224
    3/8 - 36/7*y ≤ 9*(1/3 - 7/24 + 4*y - 4*b/3) ∧ b ≤ 9*y := by
  grind

theorem high (u v : Rat) (lo : 0 ≤ u) (mono : u ≤ v) :
    let y := (171/224)*(1/9+8/9*(17/171))*u + (53/224)*v
    let b := (171*u+53*v)/224
    36/7*y - 1/2 ≤ 9*(1/3 - 7/18 + 4*y - 4*b/3) ∧ b ≤ 9*y := by
  grind

theorem ghost (d u q f v Q x : Rat) (lo : 0 ≤ f)
    (marks : q-f = d-u)
    (best : 162/49*(q-v)-7/8*(q+f) ≤ 162/49*Q-7/8*x) :
    (162/49-7/8)*(d-u)-162/49*v ≤ 162/49*Q-7/8*x := by grind

theorem trade (s d v : Rat) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : 17*(v*v) ≤ 19*(s*d)) :
    162/49*v ≤ 387/40*s + 311/980*d := by
  have := Rat.mul_nonneg hs hd
  have := MaskBoundary.sq (387/40*s-311/980*d)
  by_cases a : 162/49*v ≤ 387/40*s + 311/980*d
  · exact a
  have := Rat.mul_pos (show 0 < 162/49*v-(387/40*s+311/980*d) by grind)
    (show 0 < 162/49*v+(387/40*s+311/980*d) by grind)
  grind

theorem mix (n d u v Q x s ref joint y : Rat) (hn : 0 ≤ n)
    (change : 9/28*(2*Q-d) ≤ y)
    (bill : 3/8*n-7/8*x+36/7*y ≤ joint)
    (table : (162/49-7/8)*(d-u)-162/49*v ≤ 162/49*Q-7/8*x)
    (credit : 162/49*v ≤ 387/40*s + 311/980*d)
    (victims : 3/28*n-3/7*d+9*s ≤ ref)
    (pilot : 10000*u ≤ 1579*n) :
    83*(51/1000)*n ≤ 40*joint + 43*ref := by grind

theorem margin (n k pay : Rat) (hn : 0 ≤ n)
    (errors : 10000*k ≤ 1578*n)
    (bill : 9*pay + 1/20*n ≤ 4*n+32*k) :
    30000*pay + n ≤ 30000*n := by grind

end LinearMatroid.SignedSquare
