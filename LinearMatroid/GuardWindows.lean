import LinearMatroid.CutWindow
import LinearMatroid.LaminarScreen

/-! A global window dominates whole-prefix guards. Local tests only
need a set of predecessors common to all the labels being tested. -/
namespace LinearMatroid.GuardWindows
open Classical LocalOrder Freeze LaminarScreen
noncomputable section
variable {α : Type}

/-- All actual winners among Y must survive after forcing P, independently
of the order within each of the two sets. -/
theorem targets (M : Rank α) (P Y : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (before : ∀ x t, (∃ a, xs = a ++ x::t) → Y x → ∀ y, P y → y ∈ t) :
    M.r P + tally (fun x t => Y x ∧ takeItem M allItems x t) xs ≤ M.r (join P Y) := by
  have cost : tally (fun x t => Y x ∧ takeItem M allItems x t) xs ≤
      tally (pick M P Y) xs := by
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      specialize ih (fun y ys a => before y ys (by
        obtain ⟨l,rfl⟩ := a
        exact ⟨x::l,rfl⟩))
      have imp : Y x ∧ takeItem M allItems x t → pick M P Y x t := by
        intro w
        exact ⟨w.1,Rank.smaller (fun y u =>
          ⟨u.elim (before x t ⟨[],rfl⟩ w.1 y) And.left,trivial⟩) w.2.2⟩
      simp only [tally]
      grind
  have eq := total M P Y xs
  rw [show pool P Y xs = join P Y by funext x; simp [pool,join,seen,full]] at eq
  omega

/-- Enlarging the prefix and sending fewer targets to the test is safe. -/
theorem refine (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q Y Z : Mask α} (more : Sub P Q) (less : Sub Z Y) :
    M.r (join Q Z) - M.r Q ≤ M.r (join P Y) - M.r P := by
  have h := dr M xs full more Z
  have := rankMono M xs full (show Sub (join P Z) (join P Y) from
    fun x a => Or.imp id (less x) a)
  omega

/-- The missed rank in a shorter prefix cannot exceed the nullity of
a containing test set. -/
theorem early (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {P X : Mask α} (incl : Sub P X) :
    sizeOfMask P xs - M.r P ≤ sizeOfMask X xs - M.r X := by
  have cost : sizeOfMask P xs + tally (pick M P X) xs ≤ sizeOfMask X xs := by
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp : pick M P X x t → X x ∧ ¬P x := by
        intro w
        refine ⟨w.1,fun h => ?_⟩
        have e : add x (pool P X t) = pool P X t := by
          funext y
          exact propext ⟨fun a => a.elim (fun eq => by subst y; exact .inl h) id,Or.inr⟩
        exact (Nat.lt_irrefl _) (by simpa only [e] using w.2)
      have := incl x
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have := RankPath.count M xs full incl
  omega

/-- Symmetric radius w covers the early and late decisions,
even if the unresolved positions are scattered. -/
theorem bracket (n r w a b : Nat) (rank : r ≤ n) (left : a ≤ r)
    (right : b ≤ n-r) (cover : n ≤ a+b+w) :
    r-w ≤ a ∧ n-(r+w) ≤ b := by omega

end
end LinearMatroid.GuardWindows
