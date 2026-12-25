import LinearMatroid.ContextTransfer

/-! One exterior seed can change a whole group of contractions.
The diameter of the free answers is bounded by a rank drop. -/
namespace LinearMatroid.ProjectionChannel
open Classical LocalOrder Freeze ContextTransfer
variable {α : Type}

theorem sandwichCost (M : Rank α) (xs : List α) (A L U X Y : Mask α)
    (lx : Sub L X) (ly : Sub L Y) (xu : Sub X U) (yu : Sub Y U) :
    dist (pick M X A) (pick M Y A) xs + tally (pick M U A) xs ≤
      tally (pick M L A) xs := by
  have mono {B C : Mask α} (h : Sub B C) (x : α) (t : List α) :
      pick M C A x t → pick M B A x t :=
    fun p => ⟨p.1, Rank.smaller (fun z u => Or.imp_left (h z) u) p.2⟩
  unfold dist
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := mono lx x t
    have := mono ly x t
    have := mono xu x t
    have := mono yu x t
    simp only [tally]; grind

theorem diameter (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A L U X Y : Mask α) (lx : Sub L X) (ly : Sub L Y)
    (xu : Sub X U) (yu : Sub Y U) :
    dist (pick M X A) (pick M Y A) xs + M.r L + M.r (join U A) ≤
      M.r U + M.r (join L A) := by
  have eq (Z : Mask α) : pool Z A xs = join Z A := by
    funext x; simp [pool,join,seen,full]
  have a := total M L A xs
  have b := total M U A xs
  rw [eq] at a b
  have := sandwichCost M xs A L U X Y lx ly xu yu
  omega

/-- D contains the changing coordinates, K is the rest of the ground set.
This inequality needs only the indicated inclusions. -/
theorem cut (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A L D K X Y : Mask α) (inside : Sub (join L A) K)
    (lx : Sub L X) (ly : Sub L Y)
    (xu : Sub X (join L D)) (yu : Sub Y (join L D)) :
    dist (pick M X A) (pick M Y A) xs + M.r (join K D) ≤ M.r D + M.r K := by
  have a := diameter M xs full A L (join L D) X Y lx ly xu yu
  have b := dr M xs full inside D
  have c := dr M xs full (A := fun _ => False) (B := L) (fun _ h => False.elim h) D
  rw [M.zero, show join (fun _ => False) D = D by funext x; simp [join]] at c
  rw [show join (join L D) A = join (join L A) D by
    funext x; simp [join,or_left_comm,or_comm]] at a
  omega

end LinearMatroid.ProjectionChannel
