import LinearMatroid.GridDeficit

namespace LinearMatroid.ConditionalIntervals

/-- Squared loss against the initial marginal pays the posterior
variance even when the domain was selected from a transcript. -/
theorem reference (p q : Rat) :
    q*(1-q) ≤ q*(1-p)^2 + (1-q)*p^2 := by
  have h : 0 ≤ (q-p)*(q-p) := by
    rcases (show p ≤ q ∨ q ≤ p from Rat.le_total) with h | h
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have := Rat.mul_nonneg (show 0 ≤ p-q by grind) (show 0 ≤ p-q by grind)
      grind
  grind

/-- Budget of an online rank oracle. The other costs are
grid construction, address completion and regularisation. -/
theorem oracle (n k width queries : Nat) (small : k ≤ n)
    (regular : k*width ≤ n+k) (count : queries ≤ k) :
    queries*width ≤ 2*n := by
  have := Nat.mul_le_mul_right width count
  omega

/-- Expected bills over the experiment. The complement can always
be filled up to its reference budget. -/
theorem packing (record selected rest localCost fill paid : Rat)
    (partition : selected + rest = record)
    (predict : record ≤ paid + localCost + fill)
    (completion : fill ≤ rest) :
    selected - localCost ≤ paid := by grind

/-- Recursively split a population, or stop on a bad cell.
At a disclosure fork, store the two children with probability
mass already included. At a spatial split, use ordinary sums. -/
inductive Scan (eps : Rat) : Rat → Rat → Prop
  | skip {score : Rat} (h : 0 ≤ score) : Scan eps 0 score
  | stop {mass score : Rat} (h : eps*mass ≤ score) : Scan eps mass score
  | fork {x y s t : Rat} (l : Scan eps x s) (r : Scan eps y t) :
      Scan eps (x+y) (s+t)

theorem stopped {eps mass score : Rat} (tree : Scan eps mass score) :
    eps*mass ≤ score := by
  induction tree with
  | skip h => simpa using h
  | stop h => exact h
  | fork _ _ l r => rw [Rat.mul_add]; grind

/-- After clearing the record price twice, either the ordinary
comparison rate or the square root of the log query count pays. -/
theorem eliminate (r ordinary logCharge : Rat) (pos : 0 < r)
    (bill : r*r ≤ ordinary*r + logCharge) :
    r ≤ 2*ordinary ∨ r*r ≤ 2*logCharge := by
  by_cases h : r ≤ 2*ordinary
  · exact Or.inl h
  · have := Rat.mul_le_mul_of_nonneg_right (show 2*ordinary ≤ r by grind)
      (show 0 ≤ r by grind)
    right
    grind

end LinearMatroid.ConditionalIntervals
