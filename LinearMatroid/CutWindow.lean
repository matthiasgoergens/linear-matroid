import LinearMatroid.RankPath
import LinearMatroid.ShuffleBarrier

/-! Endpoint errors on opposite prefixes and the exceptional interval
in the maximal-overlap construction. Lists run expensive first. -/
namespace LinearMatroid.CutWindow
open Classical LocalOrder ShuffleBarrier
noncomputable section
variable {α : Type}

/-- The labels marked early have all their predecessors in X.
The labels marked late have all of X as predecessors. -/
def guard (X early late : Mask α) (xs : List α) :=
  ∀ x t, (∃ l, xs = l ++ x::t) →
    (early x → X x ∧ ∀ y ∈ t, X y) ∧ (late x → ∀ y, X y → y ∈ t)

theorem earlyBound (M : Rank α) (X E L : Mask α) (xs : List α)
    (h : guard X E L xs) :
    tally (fun x t => E x ∧ ¬takeItem M allItems x t) xs +
      tally (takeItem M X) xs ≤ sizeOfMask X xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have p := (h x t ⟨[],rfl⟩).1
    specialize ih (fun y ys a => h y ys (by
      obtain ⟨l,rfl⟩ := a
      exact ⟨x::l,rfl⟩))
    have imp : E x → takeItem M X x t → takeItem M allItems x t := by
      intro e w
      exact ⟨trivial,Rank.smaller (fun y u => ⟨u.1,(p e).2 y u.1⟩) w.2⟩
    have mem : takeItem M X x t → X x := And.left
    have inc : E x → X x := fun e => (p e).1
    unfold sizeOfMask at *
    simp only [tally]
    grind

theorem lateBound (M : Rank α) (X E L : Mask α) (xs : List α)
    (h : guard X E L xs) :
    tally (fun x t => L x ∧ takeItem M allItems x t) xs ≤
      tally (pick M X allItems) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have p := (h x t ⟨[],rfl⟩).2
    specialize ih (fun y ys a => h y ys (by
      obtain ⟨l,rfl⟩ := a
      exact ⟨x::l,rfl⟩))
    have imp : L x ∧ takeItem M allItems x t → pick M X allItems x t := by
      intro w
      exact ⟨trivial,Rank.smaller (fun y u =>
        u.elim (fun a => ⟨p w.1 y a,trivial⟩) id) w.2.2⟩
    simp only [tally]
    grind

theorem endpoint (M : Rank α) (X E L : Mask α) (xs : List α)
    (h : guard X E L xs) (full : ∀ x, x ∈ xs)
    (length : sizeOfMask X xs = M.r allItems) :
    tally (fun x t => E x ∧ ¬takeItem M allItems x t) xs +
    tally (fun x t => L x ∧ takeItem M allItems x t) xs ≤
      2 * (M.r allItems - M.r X) := by
  have a := earlyBound M X E L xs h
  rw [greedy_rank, show seen X xs = X by funext x; simp [seen,full]] at a
  have b := lateBound M X E L xs h
  have := RankPath.count M xs full (show Sub X allItems from fun _ _ => trivial)
  omega

/-- In the B-old orientation t incoming labels are contracted. -/
theorem firstSide (r k h t a z : Nat)
    (short : t ≤ h → r ≤ a)
    (padding : t ≤ h+r+z)
    (outside : t ≤ h ∨ h+2*r ≤ t) :
    padded r k (r+k) a z = r+k := by unfold padded; omega

/-- In the C-old orientation t old labels are selected. -/
theorem secondSide (r k h t a z : Nat)
    (remain : h+r ≤ t+a+z)
    (late : t ≤ h+r+z)
    (outside : t ≤ h ∨ h+2*r ≤ t) :
    padded r k (r+k) a z = r+k := by unfold padded; omega

end
end LinearMatroid.CutWindow
