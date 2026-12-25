import LinearMatroid.Cover

/-! One-sided rounding of priorities. Integers stand for a common
ordered refinement of keys and interval endpoints. -/
namespace LinearMatroid.ProductGrid
open Classical
noncomputable section
variable {α : Type}

def before (w : α → Nat) (i : α) (t : Nat) : Mask α :=
  fun j => j ≠ i ∧ w j < t

def wins (M : Rank α) (w : α → Nat) (i : α) (t : Nat) :=
  M.r (before w i t) < M.r (add i (before w i t))

/-- A new winner still wins if only its own priority is rounded. -/
theorem alone {M : Rank α} {w u : α → Nat} (early : ∀ j, u j ≤ w j)
    {i : α} (h : wins M u i (u i)) : wins M w i (u i) :=
  Rank.smaller (A := before w i (u i)) (B := before u i (u i))
    (fun j e => ⟨e.1, Nat.lt_of_le_of_lt (early j) e.2⟩) h

/-- Among disjoint ordered ranges at most one can give a new winner.
The other coordinates, and hence their span test, stay fixed. -/
theorem unique {M : Rank α} {w : α → Nat} {i : α} {a b : Nat}
    (sep : a ≤ b) (loss : ¬ wins M w i a) (gain : wins M w i b) : False :=
  loss (Rank.smaller (A := before w i a) (B := before w i b)
    (fun _ e => ⟨e.1, Nat.lt_of_lt_of_le e.2 sep⟩) gain)

def count (xs : List α) (p : Mask α) :=
  (xs.map fun i => if p i then 1 else 0 : List Nat).sum

theorem balance (xs : List α) (p q : Mask α) :
    count xs (fun i => ¬ (p i ↔ q i)) + count xs q =
    2 * count xs (fun i => q i ∧ ¬ p i) + count xs p := by
  induction xs with
  | nil => simp [count]
  | cons i xs ih =>
    unfold count at *
    simp only [List.map_cons, List.sum_cons]
    by_cases a : p i <;> by_cases b : q i <;> simp [a,b] at * <;> omega

/-- Equal cardinality turns the one-sided bound into a Hamming bound. -/
theorem rounding (M : Rank α) (xs : List α) (w u : α → Nat)
    (early : ∀ j, u j ≤ w j)
    (eq : count xs (fun i => wins M w i (w i)) =
          count xs (fun i => wins M u i (u i))) :
    count xs (fun i => ¬ (wins M w i (w i) ↔ wins M u i (u i))) ≤
      2 * count xs (fun i => wins M w i (u i) ∧ ¬ wins M w i (w i)) := by
  have le : count xs (fun i => wins M u i (u i) ∧ ¬ wins M w i (w i)) ≤
      count xs (fun i => wins M w i (u i) ∧ ¬ wins M w i (w i)) := by
    clear eq
    induction xs with
    | nil => simp [count]
    | cons i xs ih =>
      simp only [count, List.map_cons, List.sum_cons] at *
      apply Nat.add_le_add _ ih
      split
      next h => rw [ite_eq_left ⟨alone early h.1,h.2⟩]; omega
      next => omega
  have := balance xs (fun i => wins M w i (w i)) (fun i => wins M u i (u i))
  omega

end
end LinearMatroid.ProductGrid
