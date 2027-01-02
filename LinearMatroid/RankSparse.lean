import LinearMatroid.HiddenFrame

/-! Two projections certify agreement on the union of their retained dates. -/
namespace LinearMatroid.RankSparse
open Freeze HiddenFrame
variable {α : Type} {M : Rank α} {B E F : Mask α} {a b : α}

/-- A modular pair of contractions creates no common new dependency. -/
theorem meetSpan (xs : List α) (full : ∀ x, x ∈ xs)
    (modular : M.r (join B E) + M.r (join B F) =
      M.r B + M.r (join (join B E) F))
    (left : Sp M (join B E) b) (right : Sp M (join B F) b) : Sp M B b := by
  have d := dr M xs full (A := add b B) (B := add b (join B E))
    (fun _ h => Or.imp id Or.inl h) F
  have eq (C : Mask α) : join (add b C) F = add b (join C F) := by
    funext z; simp [add, join, or_assoc]
  rw [eq, eq] at d
  have := M.step b (join (join B E) F)
  unfold Sp at *
  omega

/-- F are future pivot dates and E are earlier nonpivots. The anchor
either dies on contracting F or survives even after both contractions.
Agreement in each view then implies agreement before either contraction. -/
theorem liftSlot (xs : List α) (full : ∀ x, x ∈ xs)
    (modular : M.r (join B E) + M.r (join B F) =
      M.r B + M.r (join (join B E) F))
    (anchor : ¬Sp M (join B E) a)
    (birth : Sp M (join B F) a ∨ ¬Sp M (join (join B E) F) a)
    (colour : Sp M (add a (join B E)) b)
    (atCut : Sp M (add a (join B F)) b) : Sp M (add a B) b := by
  have eq (C D : Mask α) : join (add a C) D = add a (join C D) := by
    funext z; simp [add, join, or_assoc]
  apply meetSpan (E := E) (F := F) xs full
  · simp only [eq]
    have p := M.step a B
    have q := M.step a (join B E)
    have r := M.step a (join B F)
    have s := M.step a (join (join B E) F)
    rcases birth with dead | live
    · have d := M.diminish a B (join B E) (fun _ h => Or.inl h)
      have e := M.diminish a (join B F) (join (join B E) F)
        (fun _ h => Or.imp Or.inl id h)
      have g := M.diminish a (join B E) (join (join B E) F) (fun _ h => Or.inl h)
      unfold Sp at *
      -- The anchor is a nonloop in its colour, so E preserves it.
      omega
    · unfold Sp at live
      have u := Rank.smaller (A := join B E) (fun _ h => Or.inl h) (Nat.lt_of_not_ge live)
      have v := Rank.smaller (A := join B F) (fun _ h => Or.imp Or.inl id h) (Nat.lt_of_not_ge live)
      have w := Rank.smaller (A := B) (fun _ h => Or.inl h) u
      omega
  · rwa [eq]
  · rwa [eq]

end LinearMatroid.RankSparse
