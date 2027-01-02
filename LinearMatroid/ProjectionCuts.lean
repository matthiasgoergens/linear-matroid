import LinearMatroid.LocalOrder

/-! Compare a scan to one with a cap on non-core labels. A common
lift bounds the total number accepted outside the core. -/
namespace LinearMatroid.ProjectionCuts
open Classical
noncomputable section
variable {α : Type}

theorem outside (M N L : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (upM : ∀ x t, takeItem M allItems x t → takeItem L allItems x t)
    (upN : ∀ x t, takeItem N allItems x t → takeItem L allItems x t) :
    tally (fun x t => takeItem M allItems x t ∧ ¬ takeItem N allItems x t) xs +
      N.r allItems ≤ L.r allItems := by
  have bound (ys : List α) :
      tally (fun x t => takeItem M allItems x t ∧ ¬ takeItem N allItems x t) ys +
        tally (takeItem N allItems) ys ≤ tally (takeItem L allItems) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have := upM x t
      have := upN x t
      simp only [tally]
      grind
  have h := bound xs
  rwa [greedy_rank,greedy_rank,show seen allItems xs = allItems by
    funext x; simp [seen,allItems,full]] at h

/-- At the first cut k extras have appeared. At the second cut
s-k core labels have appeared. Counts are greedy wins. -/
theorem loss (s k f d earlyCore earlyExtra lateCore lateExtra allExtra : Nat)
    (early : f+k ≤ earlyCore+earlyExtra+d)
    (core : earlyCore ≤ f) (late : s ≤ lateCore+lateExtra+d)
    (cap : lateExtra ≤ allExtra)
    (budget : allExtra ≤ k) :
    s ≤ lateCore + earlyExtra + 2*d := by omega

/-- Choose a prefix of free length s, and align the two class
counts with their separate cutoffs. -/
theorem clip (s k f e : Nat) (total : f+e = s) :
    max f (s-k) + min e k = s := by omega

/-- Distance to forecasts at three fixed cuts. F and E count through
the common length cut. U and V count through the two class cuts.
All deviations use a common upper bound w. -/
theorem quantiles (s k f e F E U V w : Nat)
    (density : f+e = s) (nested : f ≤ F ∧ e ≤ E ∨ F ≤ f ∧ E ≤ e)
    (low : s ≤ F+E+w) (high : F+E ≤ s+w)
    (firstLo : s-k ≤ U+w) (firstHi : U ≤ s-k+w)
    (extraLo : k ≤ V+w) (extraHi : V ≤ k+w) :
    max f (s-k) ≤ max F U+w ∧ max F U ≤ max f (s-k)+w ∧
    min e k ≤ min E V+w ∧ min E V ≤ min e k+w := by omega

/-- An element near the moving boundary can pass the combined
release but fail every bounded extra release. Counts are later rows. -/
theorem band (k a u h : Nat) (below : a+h < k) (above : k ≤ u)
    (test : Nat → Prop) (threshold : ∀ n, test n ↔ k ≤ n) :
    test u ∧ ∀ j ≤ h, ¬ test (a+j) := by
  constructor
  · exact (threshold u).mpr above
  intro j hj hit
  have := (threshold _).mp hit
  omega

end
end LinearMatroid.ProjectionCuts

namespace LinearMatroid.ProjectionCuts

/-- Clear the denominator a*u in the width of the suffix band.
After allowing for rounding there are at least q*p/(32*b)
indices when q*p/b is large enough. -/
theorem width (a u k q p b : Rat) (ql : 0 ≤ q) (pl : 0 ≤ p)
    (bl : 0 ≤ b) (al : 0 ≤ a) (ah : a ≤ 2*b) (uh : u ≤ 9/4*b)
    (gap : 3/4*p ≤ u-a) (kl : 49/100*b*q ≤ k) :
    a*u*q*p ≤ 16*b*(k*(u-a)-p*q/64*(u+a)) := by
  have qp := Rat.mul_nonneg ql pl
  have bq := Rat.mul_nonneg bl ql
  have g := Rat.mul_le_mul_of_nonneg_right kl (show 0 ≤ u-a by grind)
  have h := Rat.mul_le_mul_of_nonneg_left gap bq
  have x := Rat.mul_le_mul_of_nonneg_left (show u+a ≤ 17/4*b by grind) qp
  have y := Rat.mul_le_mul_of_nonneg_left uh al
  have z := Rat.mul_le_mul_of_nonneg_left ah bl
  have top := Rat.mul_le_mul_of_nonneg_right (show a*u ≤ 9/2*b*b by grind) qp
  have bot := Rat.mul_le_mul_of_nonneg_left
    (show 3/10*b*q*p ≤ k*(u-a)-p*q/64*(u+a) by
      have := Rat.mul_nonneg bl qp
      grind) bl
  have := Rat.mul_nonneg (Rat.mul_nonneg bl bl) qp
  grind

end LinearMatroid.ProjectionCuts
