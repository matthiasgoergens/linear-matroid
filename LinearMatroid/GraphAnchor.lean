import LinearMatroid.BlockAnchor

namespace LinearMatroid.GraphAnchor
open Classical
noncomputable section
variable {α : Type}

/-- For y in the group of a neighbour of i, a true predecessor
of i is also an L predecessor. Reverse both orders for R. -/
theorem inherited {i y : α} (w l raw : α → Nat) (src : α → α)
    (past : w (src y) ≤ w y)
    (propagate : w (src y) < w i → raw (src y) ≤ raw (src i))
    (key : raw (src y) < raw (src i) → l y < l i)
    (distinct : ∀ a b, raw a = raw b → a = b)
    (sorted : src i = src y → w y < w i → l y < l i)
    (earlier : w y < w i) : l y < l i := by
  have h := propagate (by omega)
  by_cases eq : raw (src i) = raw (src y)
  · exact sorted (distinct _ _ eq) earlier
  · exact key (by omega)

def pred (a : α → Nat) (i : α) : Mask α := fun y => a y < a i

/-- Freeze the positions in C relative to i, and move i late
relative to the rest. This gives a valid pessimistic test. -/
def late (l r : α → Nat) (C : Mask α) (i : α) : Mask α :=
  fun y => y ≠ i ∧ (if C y then l y < l i else l y < r i)

theorem sandwich (M : Rank α) (w l r : α → Nat) (C : Mask α) (i : α)
    (lw : ∀ y, l y ≤ w y) (wr : w i ≤ r i)
    (inside : ∀ y, C y → w y < w i → l y < l i)
    (h : M.r (late l r C i) < M.r (add i (late l r C i))) :
    M.r (pred w i) < M.r (add i (pred w i)) ∧
    M.r (pred l i) < M.r (add i (pred l i)) := by
  constructor
  · apply Rank.smaller _ h
    intro y e
    unfold pred at e
    refine ⟨by intro eq; subst y; omega, ?_⟩
    split
    · exact inside y (by assumption) e
    · have := lw y; omega
  · apply Rank.smaller _ h
    intro y e
    unfold pred at e
    refine ⟨by intro eq; subst y; omega, ?_⟩
    have := lw i
    split <;> omega

end
end LinearMatroid.GraphAnchor
