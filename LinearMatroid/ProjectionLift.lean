import LinearMatroid.Freeze

/-! A rank-only projection certificate. At a given threshold C is the
whole contracted set, L its cheap part, A the cheap witnesses, and U
a flat (or just a set) containing A, L and the query. Relative to U,
adding C still costs at least r(C)-r(L) units of rank. -/
namespace LinearMatroid.ProjectionLift
open Freeze
variable {α : Type}

theorem gain_exact (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C L U : Mask α) (lc : Sub L C)
    (sep : M.r U + M.r C ≤ M.r (join U C) + M.r L)
    (A : Mask α) (la : Sub L A) (au : Sub A U) :
    M.r (join A C) + M.r L = M.r A + M.r C := by
  have h := dr M xs full la C
  rw [show join L C = C by
        funext y; exact propext ⟨fun e => e.elim (lc y) id,Or.inr⟩] at h
  have := dr M xs full au C
  omega

/-- The projected rank test is identical to the test using just the
cheap contracted elements. No optimality of the contracted labels. -/
theorem lift (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C L U : Mask α) (lc : Sub L C)
    (sep : M.r U + M.r C ≤ M.r (join U C) + M.r L)
    (A : Mask α) (la : Sub L A) (au : Sub A U) (x : α) (ux : U x) :
    M.r (join A C) < M.r (add x (join A C)) ↔ M.r A < M.r (add x A) := by
  have h := gain_exact M xs full C L U lc sep A la au
  have t := gain_exact M xs full C L U lc sep (add x A)
    (fun y l => Or.inr (la y l))
    (fun y a => a.elim (fun e => e.symm ▸ ux) (au y))
  rw [show join (add x A) C = add x (join A C) by funext y; simp [join,add,or_assoc]] at t
  omega

/-- If the projected witnesses certify a rejection, all the cheaper
labels in the original instance also span the query. -/
theorem reject (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C L U : Mask α) (lc : Sub L C)
    (sep : M.r U + M.r C ≤ M.r (join U C) + M.r L)
    (A : Mask α) (la : Sub L A) (au : Sub A U) (x : α) (ux : U x)
    (cheap : Mask α) (safe : Sub A cheap)
    (projected : M.r (add x (join A C)) ≤ M.r (join A C)) :
    M.r (add x cheap) ≤ M.r cheap := by
  apply Nat.le_of_not_gt
  intro inc
  exact Nat.not_lt_of_ge projected
    ((lift M xs full C L U lc sep A la au x ux).mpr (Rank.smaller safe inc))

end LinearMatroid.ProjectionLift
