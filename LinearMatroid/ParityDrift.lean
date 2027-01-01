import Std

/-! Halving by a submodular perturbation. -/
namespace LinearMatroid.ParityDrift

/-- The only possible failure of floor halving on a square.
The four arguments are bottom, two sides, top. -/
theorem defect (a b c d : Int) (h : a+d ≤ b+c) :
    (b/2+c/2 < a/2+d/2) ↔
      (a+d = b+c ∧ a%2 = 0 ∧ d%2 = 0 ∧ b%2 = 1 ∧ c%2 = 1) := by
  omega

/-- A submodular rank added after rounding can be moved inside. -/
theorem absorb (a j : Int) : a/2 + j = (a + 2*j)/2 := by omega

/-- For each tested leaf store the change of its error marginal
across the centre, the loss available from same-side curvature, and
the actual change in centre marginal when walking the selected subset.
Only leaves with positive change are walked. -/
structure Step where
  change : Int
  loss : Int
  walk : Int
  odd : ∃ z : Int, change = 2*z+1
  nonneg : 0 ≤ loss
  selected : 0 < change → change ≤ walk + loss
  skipped : change ≤ 0 → walk = 0

theorem drift (s : Step) : s.change + 1 ≤ 2*(s.walk+s.loss) := by
  obtain ⟨z,h⟩ := s.odd
  have hn := s.nonneg
  have hp := s.selected
  have hm := s.skipped
  omega

theorem total (l : List Step) :
    (l.map Step.change).sum + (l.length : Int) ≤
      2*((l.map Step.walk).sum + (l.map Step.loss).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := drift a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    omega

/-- A submodular perturbation within oscillation B of the error
limits the increase along the entire selected path. -/
theorem block (l : List Step) (B e₀ e₁ h₀ h₁ : Int)
    (path : (l.map Step.walk).sum = e₁-e₀)
    (sub : h₁ ≤ h₀) (lo : h₀ ≤ e₀+B) (hi : e₁ ≤ h₁+B) :
    (l.map Step.change).sum + (l.length : Int) ≤
      4*B + 2*(l.map Step.loss).sum := by
  have h := total l
  omega

end LinearMatroid.ParityDrift
