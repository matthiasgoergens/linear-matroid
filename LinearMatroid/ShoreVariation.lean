import LinearMatroid.ShoreRounds

/-! Amortising edits to projected greedy increments. -/
namespace LinearMatroid.ShoreVariation
open SwapComponents
variable {α : Type}

/-- B is the new minimiser at the previous trace, A the old
minimiser at the next trace. C completes their union at cost k. -/
theorem step (s : Mask α → Int) (A B C : Mask α)
    (oldPrev newNext k : Int)
    (submod : s (cap A B) + s (cup A B) ≤ s A + s B)
    (old : oldPrev ≤ s (cap A B))
    (complete : s C ≤ s (cup A B) + k)
    (new : newNext ≤ s C) :
    (newNext - s B) - (s A - oldPrev) ≤ k := by omega

/-- Among newly needed labels, a predecessor with another release
set is already present. The others may enter at the same step. -/
theorem pending {P : α → α → Prop} {A S : Mask α} (U : α → Mask α)
    (marked : Mask α) (up : Sub S A)
    (rule : ∀ x, marked x → ∀ y, P y x → U y ≠ U x → S y)
    (same : ∀ x, marked x → ∀ y, P y x → U y = U x → ¬ A y → marked y)
    (x : α) (hx : marked x) (y : α) (p : P y x) (miss : ¬ A y) :
    U y = U x ∧ marked y := by
  have e : U y = U x := Classical.byContradiction fun n => miss (up y (rule x hx y p n))
  exact ⟨e,same x hx y p e miss⟩

/-- Signed changes with coordinatewise upper budgets. -/
inductive Edits : List Int → Nat → Prop where
  | nil : Edits [] 0
  | cons {xs : List Int} {n k : Nat} {x : Int} :
      x ≤ k → Edits xs n → Edits (x :: xs) (k+n)

theorem variation {xs : List Int} {n : Nat} (e : Edits xs n) :
    ((xs.map Int.natAbs).sum : Int) + xs.sum ≤ 2 * (n : Int) := by
  induction e with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

theorem balanced {xs : List Int} {n : Nat} (e : Edits xs n) (ends : xs.sum = 0) :
    (xs.map Int.natAbs).sum ≤ 2*n := by
  have := variation e
  omega

end LinearMatroid.ShoreVariation
