import Std

namespace LinearMatroid.ChannelBands

/-- Subtracting e times the minority probability gives convex dual
candidates. q is the old tangent evaluated at the new state, r the new minority. -/
theorem support (q r mass e cost : Rat) (hm : mass ≤ e) (hq : r ≤ q) :
    (mass-e)*q-cost ≤ (mass-e)*r-cost := by
  have := Rat.mul_nonneg (show 0 ≤ e-mass by grind) (show 0 ≤ q-r by grind)
  grind

/-- Transfer a mass bound between observations. -/
theorem drift (x y : Rat) : y*y ≤ 2*x*x + 2*(y-x)*(y-x) := by
  by_cases h : y ≤ 2*x
  · have := Rat.mul_nonneg (show 0 ≤ 2*x-y by grind) (show 0 ≤ 2*x-y by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ y-2*x by grind) (show 0 ≤ y-2*x by grind)
    grind

/-- Scales are listed from large to small, allowing omitted bands. -/
inductive Bands : Rat → List Rat → Prop
| nil {b} (pos : 0 ≤ b) : Bands b []
| cons {b a xs} (cap : a ≤ b) (tail : Bands (a/2) xs) : Bands b (a :: xs)

theorem dyadic {q : Rat} {xs : List Rat} (bands : Bands (2*q) xs) :
    xs.sum ≤ 4*q := by
  suffices ∀ b : Rat, ∀ ys, Bands b ys → ys.sum ≤ 2*b by
    have := this _ _ bands
    grind
  intro b ys h
  induction h with
  | nil => simp; grind
  | cons cap _ ih => simp only [List.sum_cons]; grind

/-- The band bound uses the later minority mass of a bad endpoint,
even when it was originally inactive. -/
theorem arrival (q d a : Rat) (lip : a-q ≤ d) (near : 2*d < a) :
    a ≤ 2*q := by grind

/-- When at least half the score mass survives, the maximum width
bounds the number of retained labels from below. -/
theorem keep (total removed errors δ : Rat) (pos : 0 < δ)
    (discard : δ*removed ≤ 2*errors) (budget : 4*errors ≤ δ*total) :
    2*removed ≤ total := by
  by_cases h : 2*removed ≤ total
  · exact h
  have := Rat.mul_pos pos (show 0 < 2*removed-total by grind)
  grind

end LinearMatroid.ChannelBands
