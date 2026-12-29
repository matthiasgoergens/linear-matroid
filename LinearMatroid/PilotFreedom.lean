import LinearMatroid.SplitWidth

/-! Rank packing for accepted copies charged to several different contexts. -/
namespace LinearMatroid.PilotFreedom
open SplitWidth
variable {α β : Type}

structure Capacity (α : Type) where
  r : Mask α → Nat
  mono : ∀ X Y, le X Y → r X ≤ r Y
  sub : ∀ X Y, r (meet X Y) + r (join X Y) ≤ r X + r Y

variable (R : Capacity α)

/-- An extra batch of copies has at most its conditional rank, even
when other batches and a larger context have already been included. -/
theorem step (T C X : Mask α) (h : le T C) (k : Nat)
    (bound : R.r (join T X) ≤ R.r T + k) :
    R.r (join C X) ≤ R.r C + k := by
  have a := R.sub C (join T X)
  have b := R.mono T (meet C (join T X)) (fun i hi => ⟨h i hi,.inl hi⟩)
  have c := R.mono (join C X) (join C (join T X))
    (fun i hi => hi.elim Or.inl (fun u => .inr (.inr u)))
  omega

def batches (C : Mask α) (copies : β → Mask α) : List β → Mask α
  | [] => C
  | x :: xs => join (batches C copies xs) (copies x)

theorem contains (C : Mask α) (copies : β → Mask α) (xs : List β) :
    le C (batches C copies xs) := by
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun i h => .inl (ih i h)

/-- Each listed label may have its own contraction witness. -/
theorem pack (C : Mask α) (copies ctx : β → Mask α) (k : β → Nat)
    (xs : List β)
    (inc : ∀ x ∈ xs, le (ctx x) C)
    (small : ∀ x ∈ xs, R.r (join (ctx x) (copies x)) ≤ R.r (ctx x) + k x) :
    R.r (batches C copies xs) ≤ R.r C + (xs.map k).sum := by
  induction xs with
  | nil => simp [batches]
  | cons x xs ih =>
    have p := step R (ctx x) (batches C copies xs) (copies x)
      (fun i h => contains C copies xs i (inc x (by simp) i h))
      (k x) (small x (by simp))
    have u := ih (fun y m => inc y (by simp [m])) (fun y m => small y (by simp [m]))
    simp only [batches,List.map_cons,List.sum_cons]
    omega

/-- Count only labels reaching the threshold. The earlier successes
whose representatives already lie in the context pay the whole threshold. -/
theorem threshold (C : Mask α) (copies ctx : β → Mask α) (k : β → Nat)
    (xs : List β) (t a : Nat)
    (inc : ∀ x ∈ xs, le (ctx x) C)
    (small : ∀ x ∈ xs, R.r (join (ctx x) (copies x)) ≤ R.r (ctx x) + k x)
    (useful : (xs.map k).sum ≤ t * xs.length)
    (accepted : t * (a + xs.length) ≤ R.r (batches C copies xs)) :
    t * a + (t * xs.length - (xs.map k).sum) ≤ R.r C := by
  have u := pack R C copies ctx k xs inc small
  rw [Nat.mul_add] at accepted
  omega

end LinearMatroid.PilotFreedom
