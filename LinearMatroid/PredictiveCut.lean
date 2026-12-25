import LinearMatroid.HardSplits

/-! Transfer a bounded test of the first answer to the second answer.
The variables below are single realised values before averaging. -/
namespace LinearMatroid.PredictiveCut

private theorem product (a b e : Rat) (h : -1 ≤ a ∧ a ≤ 1)
    (hb : -e ≤ b ∧ b ≤ e) : a*b ≤ e := by
  by_cases p : 0 ≤ b
  · have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) p
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1+a by grind) (show 0 ≤ -b by grind)
    grind

theorem transfer (test proxy actual predicted p e f : Rat)
    (ht : -1 ≤ test ∧ test ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (hy : 0 ≤ predicted ∧ predicted ≤ 1)
    (err : -e ≤ actual-predicted ∧ actual-predicted ≤ e)
    (change : -f ≤ test-proxy ∧ test-proxy ≤ f) :
    test*(actual-p) ≤ proxy*(predicted-p) + e + f := by
  have := product _ _ _ ht err
  have := product (predicted-p) _ _ (by grind) change
  grind

/-- A thresholded squared movement pays for any signed correlation
above that threshold. -/
theorem movement (proxy q p t : Rat) (h : -1 ≤ proxy ∧ proxy ≤ 1)
    (pos : 0 ≤ t) :
    2*t*(proxy*(q-p)) ≤ (q-p)*(q-p) + t*t := by
  by_cases u : 0 ≤ q-p
  · have := product proxy (q-p) (q-p) h (by grind)
    have := Rat.mul_nonneg pos (show 0 ≤ q-p-proxy*(q-p) by grind)
    by_cases b : 0 ≤ q-p-t
    · have := Rat.mul_nonneg b b; grind
    · have a : 0 ≤ t-(q-p) := by grind
      have := Rat.mul_nonneg a a; grind
  · have := product proxy (q-p) (p-q) h (by grind)
    have := Rat.mul_nonneg pos (show 0 ≤ p-q-proxy*(q-p) by grind)
    by_cases b : 0 ≤ p-q-t
    · have := Rat.mul_nonneg b b; grind
    · have a : 0 ≤ t-(p-q) := by grind
      have := Rat.mul_nonneg a a; grind

end LinearMatroid.PredictiveCut
