import LinearMatroid.LocalOrder

/-! Count ambiguous outsiders at one gap in the sample order. -/
namespace LinearMatroid.MatchedCut
open Classical LocalOrder
noncomputable section
variable {α : Type}

def forced (M : Rank α) (P T : Mask α) (x : α) :=
  M.r (fun y => P y ∨ (T y ∧ y ≠ x)) <
  M.r (add x (fun y => P y ∨ (T y ∧ y ≠ x)))

def blocked (M : Rank α) (P T : Mask α) : Mask α :=
  fun x => T x ∧ ¬ M.r P < M.r (add x P)

def gap (M : Rank α) (P T : Mask α) : Mask α :=
  fun x => T x ∧ M.r P < M.r (add x P) ∧ ¬ forced M P T x

theorem charge (M : Rank α) (P T : Mask α) (xs : List α) (nd : xs.Nodup) :
    tally (pick M P T) xs + sizeOfMask (blocked M P T) xs ≤ sizeOfMask T xs ∧
    sizeOfMask T xs ≤ tally (pick M P T) xs + sizeOfMask (blocked M P T) xs +
      sizeOfMask (gap M P T) xs := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x t ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have a : pick M P T x t → T x ∧ M.r P < M.r (add x P) :=
      fun p => ⟨p.1,Rank.smaller (fun _ h => Or.inl h) p.2⟩
    have b : T x → forced M P T x → pick M P T x t := by
      intro hx h
      refine ⟨hx,Rank.smaller ?_ h⟩
      rintro y (u|⟨v,w⟩)
      · exact .inl u
      exact .inr ⟨w,fun e => fresh (e ▸ v)⟩
    specialize ih tail
    simp only [sizeOfMask,tally,blocked,gap] at ih ⊢
    grind

theorem bounds (M : Rank α) (P T : Mask α) (xs : List α) (nd : xs.Nodup)
    (basis : M.r (pool P T xs) = sizeOfMask T xs) :
    sizeOfMask (blocked M P T) xs ≤ M.r P ∧
    M.r P ≤ sizeOfMask (blocked M P T) xs + sizeOfMask (gap M P T) xs := by
  have := charge M P T xs nd
  have h := total M P T xs
  omega

end
end LinearMatroid.MatchedCut
