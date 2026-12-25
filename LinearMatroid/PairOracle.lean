import Std

namespace LinearMatroid.PairOracle

/-- Group counts of a reference basis in the lift on m pairs. -/
theorem counts (m holes singles doubles : Nat)
    (groups : holes + singles + doubles = m)
    (size : singles + 2*doubles = m) :
    holes = doubles ∧ singles + doubles = m - doubles := by omega

/-- Swapping out a label can only destroy doubles. A common
outsider either occupies a hole or uses one unit of spare capacity. -/
theorem common (d k after newD : Nat) (valid : d ≤ k)
    (remove : after ≤ d) (insert : newD ≤ after+1)
    (hole : d = k → newD ≤ after) : newD ≤ k := by omega

/-- The first unexposed part of each common set has constant density.
Allow k/2 lost pairs from earlier replies and k/4 edits. -/
theorem density (k m seen edits pool left : Nat) (scale : m = 4*k)
    (few : 2*seen ≤ k) (small : 4*edits ≤ k)
    (many : k ≤ pool) (remaining : pool ≤ left+seen+edits) :
    m ≤ 16*left := by omega

/-- Every named row minimum lies in the exposed set once the set
contains a common alternative and is closed downwards on unseen keys. -/
theorem expose {α : Type} (rank : α → Nat) (seen : α → Prop)
    (row : α → Prop) (x y : α)
    (hit : row y) (minim : ∀ z, row z → rank x ≤ rank z)
    (past : ∀ z, rank z ≤ rank y → seen z) : seen x :=
  past x (minim y hit)

/-- A missing orientation contributes at least two symmetric
difference errors over its two possible values. -/
theorem orientation (left right : Bool) :
    (if left then 0 else 1) + (if right then 1 else 0) +
    (if left then 1 else 0) + (if right then 0 else 1) = 2 := by
  cases left <;> cases right <;> decide

/-- Stop revealing when k/2 groups have been exposed. Pay for a
stopped history by charging four units per exposure. -/
theorem damage (k seen hidden : Nat)
    (active : 2*seen < k → 2*k ≤ hidden+seen) :
    2*k ≤ hidden+4*seen := by omega

/-- A family of tests avoiding every set of earlier blockers
certifies a prefix in parallel. -/
theorem prefixCert {α : Type} (rank : α → Nat) (tests : (α → Prop) → Prop)
    (x : α) (cover : ∀ y, rank x < rank y →
      ∃ S, tests S ∧ S x ∧ S y ∧ ∀ z, S z → ¬ rank z < rank x)
    (y : α) (later : rank x < rank y) :
    ∃ S, tests S ∧ S x ∧ S y ∧ ∀ z, S z → rank x ≤ rank z := by
  obtain ⟨S,h,a,b,c⟩ := cover y later
  exact ⟨S,h,a,b,fun z hz => Nat.le_of_not_lt (c z hz)⟩

end LinearMatroid.PairOracle
