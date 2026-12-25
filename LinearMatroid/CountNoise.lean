import LinearMatroid.ScoreWindows

/-! Finite inequalities for COUNT_NOISE.md. -/
namespace LinearMatroid.CountNoise

/-- Weight, random cardinality and rank increment with fixed outside. -/
theorem dispersion (l : Rat) (xs : List (Rat × Rat × Rat))
    (ok : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.2.2 ≤ l ∧ x.2.2 ≤ x.2.1) :
    let mass := (xs.map Prod.fst).sum
    let card := (xs.map fun x => x.1*x.2.1).sum
    let inc := (xs.map fun x => x.1*x.2.2).sum
    (xs.map fun x => x.1 * max (l-x.2.1) (x.2.1-l)).sum ≤
      (mass*l-inc) + (card-inc) := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    obtain ⟨p,r,c⟩ := ok x (by simp)
    specialize ih (fun y h => ok y (by simp [h]))
    have h : 0 ≤ l+x.2.1-2*x.2.2-max (l-x.2.1) (x.2.1-l) := by
      grind
    have := Rat.mul_nonneg p h
    simp only [List.map_cons,List.sum_cons] at *
    grind

/-- Probability of crossing times routed mass is charged to distance.
Each triple gives mass, distance and the boundary probability. -/
theorem boundary (R : Rat) (xs : List (Rat × Rat × Rat))
    (ok : ∀ x ∈ xs, 0 ≤ x.1 ∧ R*x.2.2 ≤ 4*x.2.1) :
    R * (xs.map fun x => x.1*x.2.2).sum ≤
      4 * (xs.map fun x => x.1*x.2.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,r⟩ := ok x (by simp)
    specialize ih (fun y h => ok y (by simp [h]))
    have := Rat.mul_nonneg p (show 0 ≤ 4*x.2.1-R*x.2.2 by grind)
    simp only [List.map_cons,List.sum_cons]
    grind

/-- The extra term in the perturbed gap is additive across labels. -/
theorem signed_gap (fG fH gap extra : Rat) (nn : 0 ≤ fH)
    (bound : 4*(gap-fG+fH) ≤ fG+fH+4*extra) :
    4*gap ≤ 5*fG+4*extra := by grind

theorem cubic_cutoff (θ u : Rat) (hu : 0 ≤ u) (h : u ≤ θ) :
    θ*u*u ≤ θ*θ*θ := by
  have ht : 0 ≤ θ := by grind
  have pos : 0 ≤ θ-u := by grind
  have := Rat.mul_nonneg (Rat.mul_nonneg ht hu) pos
  have := Rat.mul_nonneg (Rat.mul_nonneg ht ht) pos
  grind

end LinearMatroid.CountNoise
