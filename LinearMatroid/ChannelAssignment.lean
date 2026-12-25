import Std

namespace LinearMatroid.ChannelAssignment

/-- The dyadic upper sum is at most twice the lower sum. Intervals
where the variance drops by more than four leave at least half the
lower sum on the others. -/
theorem retain_time (lo hi bad total : Rat)
    (upper : hi ≤ 2*lo) (drop : 4*bad ≤ hi) (integral : total ≤ hi) :
    total ≤ 4*(lo-bad) := by grind

/-- The diagonal dual bounds force support inside a small ball. -/
theorem support (x y d l : Rat) (hl : 0 ≤ l) (small : 21*l ≤ 1)
    (hd : 0 ≤ d) (gap : y-x ≤ d) (edge : d ≤ 3*l*(x+y)) : d ≤ 7*l*x := by
  have a := Rat.mul_nonneg hl (show 0 ≤ d+x-y by grind)
  have b := Rat.mul_nonneg hd (show 0 ≤ 1-21*l by grind)
  grind

/-- Subtraction in a column of the assignment. X_il is positive,
X_jl may be zero. Costs include the derivatives of the penalties. -/
theorem column (α β γ di dj ri rj c p q a b : Rat)
    (tight : α+γ = di+ri) (dual : β+γ ≤ dj+rj)
    (order : α-β ≤ (p-q)*(1-2*a))
    (diff : di-dj = (p-q)*(1-2*b)-2*c) :
    ri-rj ≤ 2*c+2*(p-q)*(b-a) := by grind

/-- If the positive differences sum to less than one, the rows
must share a positive column. -/
theorem overlap (xs : List (Rat × Rat))
    (unit : (xs.map Prod.fst).sum = 1)
    (tv : (xs.map (fun x => max 0 (x.1-x.2))).sum < 1) :
    ∃ x ∈ xs, 0 < x.1 ∧ 0 < x.2 := by
  suffices aux : ∀ ys : List (Rat × Rat),
      (∀ x ∈ ys, ¬(0 < x.1 ∧ 0 < x.2)) →
      (ys.map Prod.fst).sum ≤ (ys.map (fun x => max 0 (x.1-x.2))).sum by
    apply Classical.byContradiction
    intro h
    have := aux xs (fun x hx both => h ⟨x,hx,both⟩)
    grind
  intro ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    intro h
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    change x.1 + _ ≤ (if (0 : Rat) ≤ x.1-x.2 then x.1-x.2 else 0) + _
    split <;> grind

end LinearMatroid.ChannelAssignment
