import LinearMatroid.Freeze

/-! Rank budget for a two-sided sample followed by a restriction solve.
The ordered thresholds themselves are arbitrary. -/
namespace LinearMatroid.ProfileBudget
open Freeze LocalOrder
variable {α : Type}

def delta (M : Rank α) (A X : Mask α) := M.r (join A X) - M.r A

theorem delta_eq (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A X : Mask α) : M.r A + delta M A X = M.r (join A X) := by
  have h := total M A X xs
  rw [show pool A X xs = join A X by funext x; simp [pool,join,seen,full]] at h
  unfold delta
  omega

/-- A is the old basis through the later cut, P the earlier prefix,
D the retained pool through the later cut, R the local contractions
plus local rows through the later cut. U covers the local early
winners. A coverage deficiency k is allowed. -/
theorem budget (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A P D R U T : Mask α) (k : Nat)
    (ad : Sub A D) (ar : Sub A R) (ud : Sub U D) (up : Sub U P)
    (cover : M.r (join R T) ≤ M.r (join R U) + k) :
    delta M D P + delta M R T ≤ delta M A P + k := by
  have h := dr M xs full ar U
  have d : Sub (join A U) D := fun y t => t.elim (ad y) (ud y)
  have g := dr M xs full d P
  rw [show join (join A U) P = join A P by
    funext y
    exact propext ⟨fun t => t.elim (fun w => w.imp_right (up y)) Or.inr,
      fun t => t.imp_left Or.inl⟩] at g
  have := delta_eq M xs full A P
  have := delta_eq M xs full D P
  have := delta_eq M xs full R T
  omega

/-- Force extra rows. If row b was spanned at the early threshold,
it still is. The dual applies this to retained left endpoints. -/
theorem stretch (M : Rank α) (A D : Mask α) (b : α) (sub : Sub A D)
    (spanned : M.r (add b A) = M.r A) : M.r (add b D) = M.r D := by
  have := M.diminish b A D sub
  have := M.step b D
  omega

end LinearMatroid.ProfileBudget
