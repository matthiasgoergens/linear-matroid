import LinearMatroid.FeedbackSquare

/-! TWO_RATES.md. Conditional charges and distributional mixture for two
opposite uses of the same table of flags. -/
namespace LinearMatroid.TwoRates

/-- When thinning, an early unflagged label stays with probability
17/20, with an independent ticket overriding removal. -/
theorem thin (u v : Rat) (lo : 0 ≤ u) (mono : u ≤ v) :
    let y := u/12 + 13*v/60
    let b := 3*u/4 + v/4
    3/10 - 4*y ≤ 9*(1/3 - 3/10 + 4*y - 4*b/3) ∧ b ≤ 9*y := by
  grind

/-- In the promotion policy include a missing flag with probability 1/4. -/
theorem promote (u v : Rat) (lo : 0 ≤ u) (mono : u ≤ v) :
    let y := u/4 + v/4
    let b := 3*u/4 + v/4
    12*y - 3/2 ≤ 9*(1/3 - 1/2 + 4*y - 4*b/3) ∧ b ≤ 9*y := by
  grind

theorem policies (n x d Q yd yu down up : Rat)
    (removed : 3*yd ≤ d-Q) (added : Q ≤ 3*yu)
    (thinBill : 3*(n-x)/10 - 4*yd ≤ down)
    (promoteBill : 12*yu - 3*x/2 ≤ up) :
    30*n - 400*d/3 + (616*Q-171*x)/3 ≤ 100*down + 18*up := by grind

theorem ghost (d u q f v Q x : Rat) (lo : 0 ≤ f)
    (marks : q-f = d-u) (best : 616*(q-v)-171*(q+f) ≤ 616*Q-171*x) :
    445*(d-u)-616*v ≤ 616*Q-171*x := by grind

theorem variance (s d v : Rat) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : 17*(v*v) ≤ 18*(s*d)) :
    616*v ≤ 2241*s + 45*d := by
  have := Rat.mul_nonneg hs hd
  have := MaskBoundary.sq (2241*s-45*d)
  by_cases a : 616*v ≤ 2241*s + 45*d
  · exact a
  have := Rat.mul_pos (show 0 < 616*v-(2241*s+45*d) by grind)
    (show 0 < 616*v+(2241*s+45*d) by grind)
  grind

theorem mixture (n d u v Q x s down up ref : Rat) (hn : 0 ≤ n)
    (rates : 30*n - 400*d/3 + (616*Q-171*x)/3 ≤ 100*down + 18*up)
    (table : 445*(d-u)-616*v ≤ 616*Q-171*x)
    (credit : 616*v ≤ 2241*s + 45*d)
    (victims : 9*s ≤ ref) (pilot : 100000*u ≤ 15738*n) :
    665*n/100 ≤ 100*down + 18*up + 83*ref := by grind

theorem margin (n k pay : Rat) (hn : 0 ≤ n)
    (errors : 100000*k ≤ 15728*n)
    (bill : 201*9*pay + 664*n/100 ≤ 201*(4*n+32*k)) :
    200000*pay + n ≤ 200000*n := by grind

end LinearMatroid.TwoRates
