import Std

/-! A common vertex sample estimates matching values on many hidden
    graphs. Scaled loads avoid division in the trimming proof. -/
namespace LinearMatroid.FlowScreen

/-- The mass in the sampled graph at a vertex is kept if both its
    endpoints retain the corresponding prefix of their incident mass. -/
theorem trim (mass left right : Rat) (lm : left ≤ mass) (rm : right ≤ mass)
    (le : 0 ≤ left) (re : 0 ≤ right) :
    0 ≤ min left right ∧ min left right ≤ left ∧ min left right ≤ right ∧
    mass - min left right ≤ (mass-left) + (mass-right) := by
  change (0 ≤ (if left ≤ right then left else right)) ∧ _
  generalize ht : min left right = z
  change (if left ≤ right then left else right) = z at ht
  split at ht <;> grind

/-- When the vertex is selected, a block of incident mass b is
    reweighted to b/p on a hit. This is the variance after scaling by p². -/
theorem coin (p b : Rat) :
    p*(b-p*b)*(b-p*b) + (1-p)*(0-p*b)*(0-p*b) = p*(1-p)*b*b := by
  grind

/-- Independent centered increments add their variances. -/
theorem increment (p b x : Rat) :
    p*(x+b-p*b)*(x+b-p*b) + (1-p)*(x-p*b)*(x-p*b) =
    x*x + p*(1-p)*b*b := by
  grind

/-- Charge the positive overload against a variance budget, in
    units where a sampled vertex has capacity p. -/
theorem overload (p e load mean : Rat) (pos : 0 ≤ p) (he : 0 ≤ e)
    (cap : mean ≤ p) :
    2*e*p*max 0 (load-p) ≤ e*e*p*p + (load-mean)*(load-mean) := by
  have sq (x : Rat) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Rat.mul_nonneg h h
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind
  have := sq (e*p-(load-mean))
  have := Rat.mul_nonneg (Rat.mul_nonneg he pos) (show 0 ≤ p-mean by grind)
  have := sq (e*p)
  have := sq (load-mean)
  generalize ht : max 0 (load-p) = z
  change (if (0 : Rat) ≤ load-p then load-p else 0) = z at ht
  split at ht
  · subst z
    grind
  · subst z
    grind

/-- A small per-block cap gives small conditional variance. -/
theorem capStep (p e b : Rat) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (bound : b ≤ e*e*p) : p*(1-p)*b*b ≤ e*e*p*p*b := by
  have := Rat.mul_le_mul_of_nonneg_left bound (Rat.mul_nonneg hp hb)
  have := Rat.mul_nonneg (Rat.mul_nonneg hp hb) (Rat.mul_nonneg hp hb)
  grind

/-- The chosen plan need only have a spread matching to rule out
    selection of a bad plan. The comparator uses the upper bound alone. -/
theorem selectPlan (r s estimate other witness optimum err gap : Rat)
    (choose : s-other ≤ r-estimate)
    (lower : witness-err ≤ estimate) (upper : other ≤ optimum+err)
    (good : s-optimum ≥ gap+2*err) :
    gap ≤ r-witness := by
  grind

end LinearMatroid.FlowScreen
