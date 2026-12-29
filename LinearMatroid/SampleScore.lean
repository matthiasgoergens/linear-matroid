import Std

/-! Algebra of robust sample-only votes. Scores and probability masses
can be scaled to integers. -/
namespace LinearMatroid.SampleScore

/-- Pair the off and on worlds of a label. Its leave-in vote agrees. -/
theorem flip (off on weight scale vote : Int)
    (inv : on * weight = (off + on) * scale) :
    on * (weight * vote) = (off + on) * (scale * vote) := by
  rw [← Int.mul_assoc, inv, Int.mul_assoc]

/-- A unit change of count is worth one unit of score at most. -/
theorem robust (v guess w truth : Int) (hw : 0 ≤ w)
    (sign : truth = 1 ∨ truth = -1) :
    w * (truth * v) ≤ w * (truth * guess) + w * max (guess-v) (v-guess) := by
  rw [← Int.mul_add]
  apply Int.mul_le_mul_of_nonneg_left _ hw
  rcases sign with rfl | rfl <;> simp <;> omega

/-- Saturating the aggregate at either endpoint loses at most
the excess of the available absolute mass over the budget. -/
theorem clip (score mass budget : Int) (h : 0 ≤ budget) (up : score ≤ mass) :
    score ≤ max (-budget) (min budget score) + max 0 (mass-budget) := by omega

/-- When a release moves one unit at x, the contribution elsewhere
changes by at most one. The entire score moves by at most two. -/
theorem step (x other before after : Int)
    (vx : -1 ≤ x ∧ x ≤ 1) (vo : -1 ≤ other ∧ other ≤ 1)
    (eq : after = before + x + other) :
    before - 2 ≤ after ∧ after ≤ before + 2 ∧ after ≤ before + x + 1 := by omega

/-- For size s, let a be the sampled mean score and v the mean vote
of one uniform held label. The next layer averages (s+1)v.
Clear denominators by a common scale d. -/
theorem layer (s n a v d : Int) (hs : 0 ≤ s) (hn : s ≤ n)
    (margin : s*d ≤ a + (n-s)*v)
    (change : (s+1)*v ≤ a + v + d) :
    s*s*d ≤ n*a + (n-s)*d := by
  have u := Int.mul_le_mul_of_nonneg_left margin hs
  rw [Int.add_mul, Int.one_mul] at change
  have b := Int.mul_le_mul_of_nonneg_left (show s*v ≤ a+d by omega) (Int.sub_nonneg.mpr hn)
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_left_comm s (n-s) v] at u
  rw [Int.mul_add, Int.sub_mul n s a] at b
  omega

end LinearMatroid.SampleScore
