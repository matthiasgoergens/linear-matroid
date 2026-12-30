import LinearMatroid.GridDefect

/-! Shared winners of the row-first and column-first scans of two flags. -/
namespace LinearMatroid.SharedCells
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

/-- In a cell X both scans have predecessors contained in D, the union
of earlier rows and earlier columns. The same tie order is used in X. -/
theorem common (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P Q D X : Mask α) (p : Sub P D) (q : Sub Q D) :
    M.r (join D X) ≤ M.r D +
      tally (fun x t => pick M P X x t ∧ pick M Q X x t) xs := by
  have h := total M D X xs
  rw [show pool D X xs = join D X by funext x; simp [pool,join,seen,full]] at h
  rw [← h]
  apply Nat.add_le_add_left
  clear h full
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have sub (U : Mask α) (s : Sub U D) : pick M D X x t → pick M U X x t :=
      fun w => ⟨w.1, Rank.smaller (fun y z => Or.imp (s y) id z) w.2⟩
    have := sub P p
    have := sub Q q
    simp only [tally] at *
    grind

/-- In either dimension, the corner gains plus the codimension of
the covered union cannot exceed the available rank increment. -/
theorem corner (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (D X Y : Mask α) :
    M.r (join D (MaskLayers.meet X Y)) + M.r (join (join D X) Y) ≤
      M.r (join D X) + M.r (join D Y) := by
  have t := dr M xs full (show Sub (join D (MaskLayers.meet X Y)) (join D X)
    from fun x h => h.imp_right (fun z => z.1)) Y
  rw [show join (join D (MaskLayers.meet X Y)) Y = join D Y by
    funext x; simp only [join,MaskLayers.meet]; grind] at t
  omega

/-- Telescoping a row. The residual column increments shrink when
the entry prefix is contracted. -/
theorem row (r c u shared rest nU rest0 : Nat)
    (a : c + shared + rest = r) (b : nU + rest0 = r)
    (shrink : rest ≤ rest0) :
    u - c - shared ≤ u - nU := by omega

end
end LinearMatroid.SharedCells
