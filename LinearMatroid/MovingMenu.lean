import LinearMatroid.ChainConflicts

/-! Transferring chain clashes to a pair of moving centres. -/
namespace LinearMatroid.MovingMenu
open Classical
variable {α : Type}

def diff (A B : Mask α) (x : α) := ¬ (A x ↔ B x)

/-- The original chain differences pay once for each changed membership,
whether it lies on the chain or blocks a conflict outside it. -/
theorem remaining (xs : List α) (S A B U V C : Mask α)
    (outside : ∀ x, C x → ¬ S x)
    (clashes : sizeOfMask (fun x => S x ∧ diff U V x) xs ≤ sizeOfMask C xs) :
    sizeOfMask (fun x => S x ∧ diff A B x) xs ≤
      sizeOfMask (fun x => C x ∧ ¬ diff A U x ∧ ¬ diff B V x) xs +
      sizeOfMask (diff A U) xs + sizeOfMask (diff B V) xs := by
  have localBound (ys : List α) :
      sizeOfMask (fun x => S x ∧ diff A B x) ys + sizeOfMask C ys ≤
      sizeOfMask (fun x => S x ∧ diff U V x) ys +
      sizeOfMask (fun x => C x ∧ ¬ diff A U x ∧ ¬ diff B V x) ys +
      sizeOfMask (diff A U) ys + sizeOfMask (diff B V) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have sub (a : S x ∧ diff A B x) (u : ¬ diff A U x) (v : ¬ diff B V x) :
          S x ∧ diff U V x := by unfold diff at *; grind
      have := outside x
      unfold sizeOfMask at ih ⊢
      simp only [tally]
      grind
  have := localBound xs
  omega

/-- One exchange improving the price order improves every prefix count.
The other elements are represented by a common count. -/
theorem improves (w : α → Nat) (x y : α) (cheap : w y < w x) (cut common : Nat) :
    common + (if w x ≤ cut then 1 else 0) ≤
    common + (if w y ≤ cut then 1 else 0) := by split <;> split <;> omega

/-- A pivot on a fresh outsider enlarges the set of off-chain changes. -/
theorem fresh (S A B D : Mask α) (x : α) (off : ¬ S x)
    (same : A x ↔ B x) (flip : D x ↔ ¬ B x)
    (rest : ∀ z, ¬ S z → z ≠ x → (D z ↔ B z)) :
    (fun z => ¬ S z ∧ diff A D z) = add x (fun z => ¬ S z ∧ diff A B z) := by
  funext z
  simp only [diff,add]
  by_cases h : z = x
  · subst z; grind
  · grind

/-- Ticket accounting. At least half the voting tickets pay,
and a paying pair retains at most half of its tickets. -/
theorem decay (total voting paid next : Nat)
    (median : voting ≤ 2*paid) (halved : 2*next+paid ≤ 2*total) :
    4*next+voting ≤ 4*total := by omega

end LinearMatroid.MovingMenu
