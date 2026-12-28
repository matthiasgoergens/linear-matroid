import LinearMatroid.LocalTransfer

/-! Factor a square exchange across a triangular cut. -/
namespace LinearMatroid.LiveCycles
open LocalOrder Freeze
variable {α : Type}

/-- Replacing E by something it spans cannot increase rank, even with context. -/
theorem replace (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (E F T : Mask α) (span : M.r (join E F) = M.r E) :
    M.r (join F T) ≤ M.r (join E T) := by
  have h := dr M xs full (A := E) (B := join E F) (fun _ h => Or.inl h) T
  have l := LaminarScreen.rankMono M xs full (U := join F T) (V := join (join E F) T)
    (by unfold Sub join; grind)
  omega

/-- E is the exterior plus the first row block. F replaces that block
by its matched columns. J and Y are the remaining rows and columns.
Each can add at most d ranks, and the rows attain d over E. -/
theorem triangular (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (E F J Y : Mask α) (d : Nat)
    (span : M.r (join E F) = M.r E)
    (rows : M.r (join E J) = M.r E + d)
    (rowBound : M.r (join F J) ≤ M.r F + d)
    (colBound : M.r (join F Y) ≤ M.r F + d) :
    M.r (join F Y) = M.r (join E J) ↔
      M.r (join F J) = M.r (join E J) ∧ M.r (join E Y) = M.r (join E J) := by
  have sub : Sub F (join E F) := fun _ h => Or.inr h
  have le := LaminarScreen.rankMono M xs full sub
  have eq (h : M.r F = M.r E) (T : Mask α) : M.r (join F T) = M.r (join E T) := by
    have rev : M.r (join F E) = M.r F := by
      rw [show join F E = join E F by funext x; simp [join, or_comm], span, h]
    exact Nat.le_antisymm (replace M xs full E F T span) (replace M xs full F E T rev)
  constructor
  · intro h
    have e : M.r F = M.r E := by omega
    rw [eq e J, ← eq e Y]
    exact ⟨rfl,h⟩
  · rintro ⟨a,b⟩
    exact (eq (by omega) Y).trans b

end LinearMatroid.LiveCycles
