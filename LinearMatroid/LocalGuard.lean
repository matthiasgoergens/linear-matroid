import LinearMatroid.AnchorFilter
import LinearMatroid.ImprovingCuts

/-! The protected set grows, while the whole pilot shrinks. -/
namespace LinearMatroid.LocalGuard
open Classical LocalOrder AnchorFilter Freeze
noncomputable section
variable {α : Type}

/-- A guard whose improving support is outside this query cannot win.
The supplied support spans the guard in the projected matroid. -/
theorem outside (M : Rank α) (D U T C : Mask α) (y : α) (t : List α)
    (span : M.r (add y C) ≤ M.r C) (rows : Sub C D)
    (safe : ∀ b, C b → U b → b ∈ t) :
    ¬ query M D U T y t := by
  intro win
  apply Nat.not_lt_of_ge span
  refine Rank.smaller ?_ win.2
  intro b h
  by_cases u : U b
  · exact .inr ⟨safe b h u, .inl ⟨rows b h, fun z => z.2 u⟩⟩
  exact .inl ⟨rows b h, u⟩

/-- A pilot winner still offered in the next backbone wins there and
in the next pilot. U is the child, V the parent. -/
theorem keep (M : Rank α) (D U V T T' P' : Mask α)
    (larger : Sub U V) (thin : Sub T' T) (back : Sub P' T')
    (disj : ∀ y, T y → ¬ D y) (x : α) (t : List α)
    (stays : D x ∨ P' x) (win : query M D U T x t) :
    query M D V T' x t ∧ query M D V P' x t := by
  exact ⟨promote M D U V T T' larger thin x t (Or.imp_right (back x) stays) disj win,
    promote M D U V T P' larger (fun y h => thin y (back y h)) x t stays disj win⟩

/-- Only the old whole-ground backbone basis needs carrying forward.
A new pilot winner already offered in that backbone belongs to it. -/
theorem carry (M : Rank α) (D P T : Mask α) (V : Mask α)
    (back : Sub P T) (x : α) (t : List α) (stays : D x ∨ P x)
    (win : query M D V T x t) : takeItem M (join D P) x t := by
  exact restrict_take (fun y h => Or.imp_right (back y) h) stays
    (SquareRepair.release M D _ T x t win)

/-- The external label is either sampled or ineligible as a guard.
All other guards in the request ignore that label's coin. -/
theorem price (M : Rank α) (D U P : Mask α) (x : α) (t xs : List α)
    (nd : xs.Nodup) (mem : x ∈ xs) (p : Rat)
    (retained : Mask α → Mask α)
    (same : ∀ S y, y ≠ x → (retained (add x S) y ↔ retained S y)) :
    let empty : Mask α := fun _ => False
    let f := fun S => light M D U x t (join P (retained S))
    ReleaseTail.mean p (BlockSponsor.gated x f) xs empty =
      p * ReleaseTail.mean p f xs empty := by
  intro empty f
  apply BlockSponsor.coin p x f _ xs nd mem empty (by simp [empty])
  intro S
  have eq : add x (join P (retained (add x S))) = add x (join P (retained S)) := by
    funext y
    by_cases e : y = x
    · simp [add,e]
    · simp [add,join,e,same S y e]
  unfold f light
  rw [eq]

/-- The unresolved part of the old backbone consists of the places
taken by ordinary sampled challengers, both local and external. -/
theorem cost {rank kept inside ext sample inherited added : Nat}
    (partition : rank = kept + inside + ext)
    (few : inside ≤ sample) (fixed : kept ≤ inherited)
    (small : added ≤ sample) :
    rank - inherited + added ≤ 2*sample + ext := by omega

end
end LinearMatroid.LocalGuard
