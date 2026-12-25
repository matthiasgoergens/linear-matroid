import LinearMatroid.ReadLimit

namespace LinearMatroid.ReadDivergence

/-- Conditional inclusion-exclusion at a destination, with l
distinct neighbours and independent retention probability p. -/
theorem hit (p l : Rat) (hp : 0 ≤ p) (hl : 0 ≤ l) (cap : l*p ≤ 1) :
    l*p/2 ≤ l*p - l*(l-1)/2*p*p := by
  have a := Rat.mul_nonneg hl hp
  have b := Rat.mul_nonneg a (show 0 ≤ 1-l*p by grind)
  have c := Rat.mul_nonneg a hp
  grind

/-- Charge multiplicity at most two, then average the chosen
destination surplus over the thinned targets. -/
theorem thin (p e a r distinct profit : Rat) (hp : 0 ≤ p)
    (mult : e ≤ 2*distinct) (avg : p*distinct/2-16*r*p*a ≤ profit) :
    p*(e/4-16*r*a) ≤ profit := by
  have := Rat.mul_nonneg hp (show 0 ≤ 2*distinct-e by grind)
  grind

/-- w is the sum of selected target weights, y the sum of maximum
hit scales per source, and g the recorded surplus. -/
theorem hitBudget (w y a g : Nat) (r : Nat) (s : a ≤ 2*y)
    (surplus : g + 16*r*w ≤ a) :
    g + 8*r*w + 4*r*w ≤ 2*y := by grind

/-- Final bound after averaging over the bands. -/
theorem absorb (work good base popular sparse : Rat)
    (h : 0 ≤ base)
    (bill : work ≤ base + 2*(good + popular + sparse))
    (p : popular ≤ base + work/64) (s : sparse ≤ base + work/16)
    (g : good ≤ base + work/16) : work ≤ 10*base := by grind

/-- Tensor summation over all possible label tuples. Dropping the
injectivity requirement leaves total weight one when each column
sums to one. -/
def mass {α : Type} (ids : List α) : List (α → Rat) → Rat
  | [] => 1
  | p::ps => (ids.map (fun i => p i * mass ids ps)).sum

theorem column {α : Type} (ids : List α) (ps : List (α → Rat))
    (norm : ∀ p ∈ ps, (ids.map p).sum = 1) : mass ids ps = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [mass,ih (fun q h => norm q (by simp [h]))]
    simpa using norm p (by simp)

end LinearMatroid.ReadDivergence
