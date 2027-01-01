import LinearMatroid.Freeze

/-! Insert one representative per incoming key over the common winners,
then scan the remaining old winners. A single set of dropped labels obeys
the contraction bound on every gap, including overlapping gaps. -/
namespace LinearMatroid.GapCapacity
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def dropped (M : Rank α) (C Y B D : Mask α) (x : α) (t : List α) :=
  B x ∧ D x ∧ ¬ pick M (join C Y) B x t

theorem account (M : Rank α) (C Y B : Mask α) (xs : List α)
    (ind : M.r C + tally (fun x _ => B x) xs = M.r (pool C B xs))
    (span : M.r (pool (join C Y) B xs) = M.r (pool C B xs)) :
    tally (dropped M C Y B B) xs = M.r (join C Y) - M.r C := by
  have eq (l : List α) : tally (dropped M C Y B B) l +
      tally (pick M (join C Y) B) l = tally (fun x _ => B x) l := by
    induction l with
    | nil => rfl
    | cons x t ih =>
      have imp : pick M (join C Y) B x t → B x := fun h => h.1
      simp only [tally, dropped] at *
      by_cases h : pick M (join C Y) B x t
      · simp [h,imp h]; omega
      · simp [h]; omega
  have := total M (join C Y) B xs
  specialize eq xs
  omega

def outside (C B D : Mask α) := fun x => C x ∨ (B x ∧ ¬D x)
def inside (B D : Mask α) := fun x => B x ∧ D x

theorem gap (M : Rank α) (C Y B D : Mask α) (xs : List α)
    (ind : M.r (outside C B D) + tally (fun x _ => inside B D x) xs =
      M.r (pool (outside C B D) (inside B D) xs))
    (span : M.r (pool (join (outside C B D) Y) (inside B D) xs) =
      M.r (pool (outside C B D) (inside B D) xs)) :
    tally (dropped M C Y B D) xs ≤
      M.r (join (outside C B D) Y) - M.r (outside C B D) := by
  rw [← account M (outside C B D) Y (inside B D) xs ind span]
  have step (x : α) (t : List α) (a : dropped M C Y B D x t) :
      dropped M (outside C B D) Y (inside B D) (inside B D) x t := by
    obtain ⟨b,d,no⟩ := a
    refine ⟨⟨b,d⟩,⟨b,d⟩,fun h => no ⟨b,Rank.smaller ?_ h.2⟩⟩
    rintro z ((e|e)|⟨m,bz⟩)
    · exact .inl (.inl (.inl e))
    · exact .inl (.inr e)
    · by_cases dz : D z
      · exact .inr ⟨m,bz,dz⟩
      · exact .inl (.inl (.inr ⟨bz,dz⟩))
  clear ind span
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [tally]
    by_cases a : dropped M C Y B D x t
    · simp [a, step x t a, ih]
    · simp only [a, ite_false, Nat.zero_add]; omega
end
end LinearMatroid.GapCapacity
