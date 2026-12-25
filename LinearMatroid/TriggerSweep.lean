import LinearMatroid.UnseenFlood

namespace LinearMatroid.TriggerSweep

/-- Either an answer forced by the final negative threshold has
substantial mass but probability below 1/2, or with probability
at least 1/4 we cover every remaining negative test. -/
theorem quantile (total upper lower hit done : Nat)
    (hi : total ≤ 4*upper) (lo : 3*total ≤ 4*lower)
    (union : lower+hit ≤ total+done) :
    (total ≤ 4*upper ∧ 2*hit < total) ∨ total ≤ 4*done := by omega

/-- If the answer to slot ≥ w is yes and w covers the last no,
every remaining negative answer follows by transitivity. -/
theorem skip (slot w last t : Nat)
    (ok : w ≤ slot) (through : last ≤ w) (asked : t ≤ last) :
    t ≤ slot := by omega

/-- The walk need only look at positive answers already reported.
An outsider entering by time t must really be before t. -/
theorem upperOnly (slot t : Nat) (inside reported missed : Prop)
    (rule : inside ↔ slot < t)
    (honest : reported → slot < t)
    (mark : inside → ¬reported → missed)
    (ordinary : ¬missed) : reported ↔ inside := by grind

/-- A late first test of a missed outsider must succeed even
at the previous position, including the final sentinel step. -/
theorem pretest (slot t next : Nat) (early : slot < t)
    (late : t < next) : slot < next - 1 := by omega

/-- Conditional on the replies before a test, its two positive
outcomes partition the mass of the triggering event. -/
theorem batch (old fresh no total : Rat)
    (all : old + fresh + no = total) :
    old + fresh = total - no := by grind

/-- Compare the two posterior probabilities using only products.
D is the reciprocal of the square root of the sweep threshold. -/
theorem jump (prior post D : Rat) (pos : 0 < D)
    (small : D*D*prior < 1) (high : 1 ≤ D*post) :
    D*prior < post := by
  apply Rat.lt_of_mul_lt_mul_left _ (show 0 ≤ D by grind)
  grind

/-- Counts scaled by a common denominator. U missed admissions,
R final unresolved rows, T geometric errors and skips, J patches,
L missed admissions followed by a large posterior jump. -/
theorem accuracy (n U R T J L : Nat)
    (sweep : 2^19*U ≤ 2^19*L + 8*n + J + 2*U)
    (weighted : 2^32*R ≤ 8*n + J + 2*U)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n) (few : L ≤ n) :
    2^16*(R+T) ≤ n := by omega

end LinearMatroid.TriggerSweep
