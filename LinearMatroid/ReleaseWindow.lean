import LinearMatroid.OrderedRelease

/-! Project a scan onto disjoint row windows. All seeds starting
before a window fit in a common flat. Each local charge can supply
at most one more independent direction. -/
namespace LinearMatroid.ReleaseWindow
open Classical LocalTimes LocalOrder LaminarScreen
variable {α : Type}

/-- M is the projected rank on a single window. F accounts for
old seed directions. A is the bill assigned to this window, including
missed tests when necessary. D consists of the demanded directions. -/
theorem bill (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (F A D : Mask α) (cover : ∀ x, D x → spans M (fun z => F z ∨ A z) x) :
    M.r D ≤ M.r F + sizeOfMask A xs := by
  have cost (ys : List α) : tally (pick M F A) ys ≤ sizeOfMask A ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp : pick M F A x t → A x := And.left
      simp only [tally,sizeOfMask] at *
      grind
  have eq := total M F A xs
  rw [show pool F A xs = (fun z => F z ∨ A z) by
    funext z; simp [pool,seen,full]] at eq
  have h := rankMono M xs full (U := D)
    (V := fun z => (F z ∨ A z) ∨ D z) (fun _ a => Or.inr a)
  rw [TreeSpans.absorbed xs full cover] at h
  have := cost xs
  omega

/-- Local bills can only spend each label once. -/
theorem combine (xs : List α) (A B C : Mask α)
    (disj : ∀ x, A x → B x → False)
    (paid : ∀ x, A x ∨ B x → C x) :
    sizeOfMask A xs + sizeOfMask B xs ≤ sizeOfMask C xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    specialize disj x
    specialize paid x
    simp only [sizeOfMask,tally] at *
    grind

end LinearMatroid.ReleaseWindow
