import Std

/-! Parity and first-exit lemmas for the height bound on lattice flags. -/
namespace LinearMatroid.LatticeColour

def alt (p : Bool) : List Bool → Nat
  | [] => 1
  | x :: xs => if x = p then alt (!p) xs else 0

def eraseCount (p : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => alt p xs + if x = p then eraseCount (!p) xs else 0

/-- The number of one-position deletions leaving an alternating word
starting with p has odd parity precisely for alternating nonempty words,
regardless of the first sign. -/
theorem deletionParity (xs : List Bool) (p : Bool) :
    eraseCount p xs % 2 = (alt p xs + alt (!p) xs) % 2 := by
  induction xs generalizing p with
  | nil => decide +revert
  | cons x xs ih =>
    have h := ih (!p)
    cases x <;> cases p <;> simp [eraseCount, alt] at h ⊢ <;> omega

/-- Comparable signed faces along an alternating chain have strictly
increasing sums of the two heights. -/
theorem step {α : Type} (height : α → Nat) (colour : α → α → Bool)
    (a b c d : α)
    (left : a = c ∨ height a < height c)
    (right : b = d ∨ height b < height d)
    (flip : colour a b ≠ colour c d) :
    height a + height b < height c + height d := by
  rcases left with rfl|l <;> rcases right with rfl|r
  · exact False.elim (flip rfl)
  all_goals omega

/-- Test whether at least one of the listed terms has fired.
Here P j says the chain at time j is still below their meet. -/
def firstExit (P : Nat → Prop) (j : Nat) : Prop :=
  (¬ P j) ∧ ∀ i, i < j → P i

theorem collision (P Q : Nat → Prop) (same : ∀ i, P i ↔ Q i)
    (j k : Nat) (a : firstExit P j) (b : firstExit Q k) : j = k := by
  rcases Nat.lt_trichotomy j k with l|e|r
  · exact False.elim (a.1 ((same j).mpr (b.2 j l)))
  · exact e
  · exact False.elim (b.1 ((same k).mp (a.2 k r)))

end LinearMatroid.LatticeColour
