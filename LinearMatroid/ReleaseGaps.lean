import LinearMatroid.ReleaseWindow

/-! At a proposed gap, scan the outsiders cheaper than the next row.
A genuine round can only spend the rank contributed by the winners
in this gap. Different groups need not have disjoint row supports. -/
namespace LinearMatroid.ReleaseGaps
open Classical LocalOrder LocalTimes LaminarScreen OrderedRelease
variable {α : Type} {M : Rank α}

theorem freshRank {P : Mask α} {t : List α} (h : Fresh M P t) :
    M.r (fun z => P z ∨ z ∈ t) = M.r P + t.length := by
  induction h with
  | nil => simp
  | @cons x t _ gain ih =>
    have eq : (fun z => P z ∨ z ∈ x :: t) = add x (fun z => P z ∨ z ∈ t) := by
      funext z
      simp only [add, List.mem_cons]
      apply propext
      grind
    rw [eq, List.length_cons]
    have := M.step x (fun z => P z ∨ z ∈ t)
    unfold spans at gain
    omega

/-- P consists of preceding rows and old charges. J contains
the actual new winning outsiders. A lists the fresh charges. -/
theorem cost (xs : List α) (full : ∀ x, x ∈ xs)
    {P J : Mask α} {A : List α} (fresh : Fresh M P A)
    (paid : ∀ y, y ∈ A → spans M (fun z => P z ∨ J z) y) :
    A.length ≤ sizeOfMask J xs := by
  have h := ReleaseWindow.bill M xs full P J (fun z => P z ∨ z ∈ A) (by
    rintro y (e|e)
    · exact TreeSpans.flat xs full (fun _ a => a) (Or.inl e) rfl
    exact paid y e)
  rw [freshRank fresh] at h
  omega

/-- If old winners are covered, every hit at this gap is paid by
the new winners over the current floor. -/
theorem hit (xs : List α) (full : ∀ x, x ∈ xs)
    {P J W : Mask α} {y : α} (old : ∀ x, W x → spans M P x)
    (greedy : spans M (fun z => P z ∨ J z ∨ W z) y) :
    spans M (fun z => P z ∨ J z) y := by
  apply through xs full greedy
  rintro z (e|e|e)
  · exact TreeSpans.flat xs full (fun _ a => a) (Or.inl e) rfl
  · exact TreeSpans.flat xs full (fun _ a => a) (Or.inr e) rfl
  exact fun g => old z e (Rank.smaller (fun _ h => Or.inl h) g)

/-- It suffices to cover local winning outsiders by their deadlines.
P is the row prefix at y. H collects charges from all groups. -/
theorem cleanup (xs : List α) (full : ∀ x, x ∈ xs)
    {P H W : Mask α} {y : α}
    (greedy : spans M (fun z => P z ∨ W z) y)
    (deadlines : ∀ x, W x → ∃ Q K, Sub Q P ∧ Sub K H ∧
        spans M (fun z => Q z ∨ K z) x) :
    spans M (fun z => P z ∨ H z) y := by
  apply through xs full greedy
  rintro z (e|e)
  · exact TreeSpans.flat xs full (fun _ a => a) (Or.inl e) rfl
  obtain ⟨Q,K,i,j,h⟩ := deadlines z e
  exact fun g => h (Rank.smaller (fun a u => u.imp (i a) (j a)) g)

end LinearMatroid.ReleaseGaps
