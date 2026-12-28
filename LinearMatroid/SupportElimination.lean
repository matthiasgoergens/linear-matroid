import LinearMatroid.TransposeForest

/-! A local projection turns all spare labels into candidates on its boundary.
The cheaper certificate list may alternate between both sides. -/
namespace LinearMatroid.SupportElimination
open Freeze HiddenFrame LaminarScreen TransposeForest
variable {α : Type}

/-- If the row sets A and B cover a basis and overlap in C, their
initial ranks are modular. A list of earlier labels, each spanned
on one side given its predecessors, preserves the intersection rule. -/
theorem boundary (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A B C : Mask α) (l : List α) (x : α)
    (ca : Sub C A) (cb : Sub C B)
    (modular : M.r A + M.r B = M.r C + M.r (join A B))
    (step : ∀ t y a, l = a ++ y::t →
      Sp M (context A t) y ∨ Sp M (context B t) y)
    (localSupport : Sp M (context A l) x)
    (projected : Sp M (context B l) x) :
    Sp M (context C l) x := by
  have sep := separate M A B C l ca cb step
  have sub : Sub (add x (context C l)) (add x (context A l)) :=
    fun _ h => h.imp_right (fun p => p.imp_left (ca _))
  have s := dr M xs full sub (add x (context B l))
  have eq : join (add x (context C l)) (add x (context B l)) =
      add x (context B l) := by
    funext i; unfold add context join; grind [Sub]
  rw [eq] at s
  have mono := rankMono M xs full (U := join A B)
    (V := join (add x (context A l)) (add x (context B l)))
    (by unfold add context join Sub; grind)
  unfold Sp at *
  omega

/-- In a projection one may ignore all outsiders without local rows
in their supports. This transfers a local winner to the full scan. -/
theorem winner (M : Rank α) (xs : List α) (full : ∀ y, y ∈ xs) (S V : Mask α) (l : List α) (x : α)
    (hits : ∀ y, V y → y ∈ l)
    (step : ∀ t y a, l = a ++ y::t → ¬ V y → Sp M (context S t) y)
    (win : ¬ Sp M (join S V) x) : ¬ Sp M (fun y => y ∈ l) x := by
  have same := localRank M S V l hits step
  intro h
  have hx := up h (Y := context S l) (fun _ p => .inr p)
  have sub : Sub (join S V) (context S l) := fun i p => p.imp_right (hits i)
  have inc := rankMono M xs full (U := add x (join S V)) (V := add x (context S l))
    (fun _ p => p.imp_right (sub _))
  apply win
  unfold Sp at hx ⊢
  omega

end LinearMatroid.SupportElimination
