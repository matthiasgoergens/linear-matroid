import LinearMatroid.ProductGrid

/-! Ambiguity of greedy over intervals of possible positions.
Endpoint ties can be separated using extra slots in a common strict order. -/
namespace LinearMatroid.ProductExact
open Classical ProductGrid
noncomputable section
variable {α : Type}

theorem sandwich (M : Rank α) (l w r : α → Nat)
    (lw : ∀ j, l j ≤ w j) (wr : ∀ j, w j ≤ r j) (i : α) :
    (wins M l i (r i) → wins M w i (w i)) ∧
    (wins M w i (w i) → wins M r i (l i)) := by
  constructor
  · exact Rank.smaller (A := before w i (w i)) (B := before l i (r i))
      (fun j e => ⟨e.1, Nat.lt_of_le_of_lt (lw j) (Nat.lt_of_lt_of_le e.2 (wr i))⟩)
  · exact Rank.smaller (A := before r i (l i)) (B := before w i (w i))
      (fun j e => ⟨e.1, Nat.lt_of_le_of_lt (wr j) (Nat.lt_of_lt_of_le e.2 (lw i))⟩)

theorem split (xs : List α) (p q : Mask α) (h : Sub p q) :
    count xs (fun i => q i ∧ ¬ p i) + count xs p = count xs q := by
  induction xs with
  | nil => simp [count]
  | cons i xs ih =>
    simp only [count,List.map_cons,List.sum_cons] at *
    specialize h i
    by_cases a : p i <;> by_cases b : q i <;> simp [a,b] at * <;> omega

/-- Charge all undecided bits, including those at fixed point keys,
to single-coordinate moves against two common completions. -/
theorem ambiguity (M : Rank α) (xs : List α) (l r : α → Nat)
    (lr : ∀ i, l i ≤ r i)
    (eq : count xs (fun i => wins M l i (l i)) =
          count xs (fun i => wins M r i (r i))) :
    count xs (fun i => wins M r i (l i) ∧ ¬ wins M l i (r i)) =
    count xs (fun i => wins M r i (l i) ∧ ¬ wins M r i (r i)) +
    count xs (fun i => wins M l i (l i) ∧ ¬ wins M l i (r i)) := by
  have h := sandwich M l l r (fun _ => Nat.le_refl _) lr
  have g := sandwich M l r r lr (fun _ => Nat.le_refl _)
  have a := split xs (fun i => wins M l i (r i)) (fun i => wins M r i (l i))
    (fun i => (h i).2 ∘ (h i).1)
  have b := split xs (fun i => wins M r i (r i)) (fun i => wins M r i (l i))
    (fun i => (g i).2)
  have c := split xs (fun i => wins M l i (r i)) (fun i => wins M l i (l i))
    (fun i => (h i).1)
  omega

theorem histories (m past j b : Nat) (geometric : 1023*past ≤ m)
    (cap : 8*(j*b) ≤ m) : 4*(40*past+j*b) ≤ m := by omega

end
end LinearMatroid.ProductExact
