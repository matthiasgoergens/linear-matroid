import Std

/-! Contracting slots. Counts are on inclusive intervals.
The stopping rule only needs the Hall inequalities containing the new job. -/
namespace LinearMatroid.IntervalContract

/-- At left endpoint l, all previously processed jobs start at l or later.
The old selected jobs in intervals starting before l therefore have the
same count as at l. Capacities can only increase to the left. -/
theorem extend (old cap : Nat → Nat → Nat) (l r t : Nat)
    (lr : l ≤ r)
    (valid : ∀ a b, a ≤ b → b ≤ t → old a b ≤ cap a b)
    (starts : ∀ a b, a ≤ l → l ≤ b → b ≤ t → old a b = old l b)
    (mono : ∀ a b, a ≤ l → l ≤ b → b ≤ t → cap l b ≤ cap a b) :
    (∀ a b, a ≤ b → b ≤ t →
      old a b + (if a ≤ l ∧ r ≤ b then 1 else 0) ≤ cap a b) ↔
    ∀ u, r ≤ u → u ≤ t → old l u < cap l u := by
  constructor
  · intro h u ru ut
    have z := h l u (by omega) ut
    simp [ru] at z
    omega
  · intro h a b ab bt
    split
    · rename_i hh
      have z := h b hh.2 bt
      have e := starts a b hh.1 (by omega) bt
      have c := mono a b hh.1 (by omega) bt
      omega
    · exact valid a b ab bt

/-- A first tight endpoint encodes the decision for all query ends at once.
Use n for the sentinel if none is tight. -/
theorem stop (used cap : Nat → Nat) (r z n t : Nat)
    (rz : r ≤ z) (tn : t < n)
    (before : ∀ u, r ≤ u → u < z → used u < cap u)
    (tight : z < n → used z = cap z) :
    (∀ u, r ≤ u → u ≤ t → used u < cap u) ↔ t < z := by
  constructor
  · intro h
    by_cases hzt : z ≤ t
    · have := h z rz hzt
      have := tight (by omega)
      omega
    · omega
  · intro h u ru ut
    exact before u ru (by omega)

/-- Prefix nullity counts emitted windows. -/
theorem emit (jobs rank out r z t : Nat) (inv : jobs = rank + out)
    (rz : r ≤ z) :
    jobs + (if r ≤ t then 1 else 0) =
      (rank + (if r ≤ t ∧ t < z then 1 else 0)) +
      (out + (if z ≤ t then 1 else 0)) := by
  split <;> split <;> split <;> omega

/-- Interval by interval, the residual Hall test implies the original one.
Conversely every original assignment must use at least the residual demand
outside the contracted slots, by the matching rank bound. -/
theorem residual (jobs rank out contracted live : Nat)
    (inv : jobs = rank + out) (capacity : rank ≤ contracted) :
    (out ≤ live → jobs ≤ contracted + live) ∧
    (∀ matched, matched ≤ rank → jobs ≤ matched + live → out ≤ live) := by
  constructor
  · omega
  · intro matched bound covers
    omega

end LinearMatroid.IntervalContract
