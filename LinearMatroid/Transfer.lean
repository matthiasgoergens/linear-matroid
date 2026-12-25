import LinearMatroid.Cover

/-!
Rank steps behind `TRANSFER.md`.

`excess M A W` is the rank that the crossers `W` add over the certain
predecessors `A`. A label that the true prefix spans but the certain
predecessors do not uses up one unit of it (`spoil`), and nothing added
to `A` gives it back (`mono`). Hence at most `r(W)` cells are spoiled
from below. The two monotonicity facts `below` and `above` are the
sandwich between the deletion and the contraction of the crossers.
-/
namespace LinearMatroid.Transfer
open Classical
noncomputable section
variable {α : Type}

def union (A W : Mask α) : Mask α := fun y => A y ∨ W y

def excess (M : Rank α) (A W : Mask α) : Nat := M.r (union A W) - M.r A

theorem add_union (x : α) (A W : Mask α) :
    union (add x A) W = add x (union A W) := by
  funext y
  simp [union, add, or_assoc]

/-- A label independent of `A` but spanned by `A ∪ W` lowers the excess.
`le` is an instance of rank monotonicity, which the bare interface only
yields on finite supports (`LaminarScreen.rankMono`). -/
theorem spoil (M : Rank α) (A W : Mask α) (x : α)
    (le : M.r (add x A) ≤ M.r (add x (union A W)))
    (free : M.r A < M.r (add x A))
    (spanned : M.r (add x (union A W)) ≤ M.r (union A W)) :
    excess M (add x A) W + 1 ≤ excess M A W := by
  have s1 := M.step x A
  have s2 := M.step x (union A W)
  have d := M.diminish x A (union A W) (fun _ h => Or.inl h)
  unfold excess
  rw [add_union]
  omega

/-- Adding any label to `A` never raises the excess. -/
theorem mono (M : Rank α) (A W : Mask α) (y : α) :
    excess M (add y A) W ≤ excess M A W := by
  have s1 := M.step y A
  have d := M.diminish y A (union A W) (fun _ h => Or.inl h)
  unfold excess
  rw [add_union]
  omega

/-- A chain of failed labels: each is free over the labels gathered so
far, spanned once the crossers `W` are added, and then joins them. The
third conjunct is the instance of rank monotonicity `spoil` needs. -/
def Chain (M : Rank α) (W : Mask α) : Mask α → List α → Prop
  | _, [] => True
  | A, x :: t =>
      M.r A < M.r (add x A) ∧
      M.r (add x (union A W)) ≤ M.r (union A W) ∧
      M.r (add x A) ≤ M.r (add x (union A W)) ∧
      Chain M W (add x A) t

/-- The number of failed labels in a chain is at most the excess of the
crossers at its start, hence at most what `W` adds in rank. -/
theorem count (M : Rank α) (W : Mask α) (xs : List α) :
    ∀ A, Chain M W A xs → xs.length ≤ excess M A W := by
  induction xs with
  | nil => intro A _; exact Nat.zero_le _
  | cons x t ih =>
    intro A h
    obtain ⟨free, spanned, le, rest⟩ := h
    have step := spoil M A W x le free spanned
    have tail := ih (add x A) rest
    simp only [List.length_cons]
    omega

/-- Lower side of the sandwich: fewer predecessors still do not span. -/
theorem below (M : Rank α) {A P : Mask α} {x : α} (h : Sub A P)
    (free : M.r P < M.r (add x P)) : M.r A < M.r (add x A) :=
  Rank.smaller h free

/-- Upper side: more predecessors still span. -/
theorem above (M : Rank α) {B P : Mask α} {x : α} (h : Sub B P)
    (spanned : M.r (add x B) ≤ M.r B) : M.r (add x P) ≤ M.r P := by
  have d := M.diminish x B P h
  omega

end
end LinearMatroid.Transfer
