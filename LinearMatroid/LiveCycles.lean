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

/-- Contract rows R, then scan all labels. Every resulting pick was
originally taken and is either deleted or still picked after deletion. -/
theorem inside (M : Rank α) (R C : Mask α) (x : α) (t : List α)
    (h : pick M R allItems x t) :
    takeItem M allItems x t ∧ (C x ∨ pick M R (fun y => ¬ C y) x t) := by
  refine ⟨⟨trivial, Rank.smaller (fun _ u => Or.inr u) h.2⟩, ?_⟩
  by_cases c : C x
  · exact Or.inl c
  · exact Or.inr ⟨c, Rank.smaller (by unfold Sub pool seen allItems; grind) h.2⟩

private theorem charge (M N : Rank α) (R C : Mask α) (xs : List α)
    (agree : ∀ t x a, xs = a ++ x::t →
      (pick M R (fun y => ¬ C y) x t ↔ pick N R (fun y => ¬ C y) x t)) :
    tally (fun x t => ¬ (takeItem M allItems x t ↔ takeItem N allItems x t)) xs +
      2 * tally (pick M R allItems) xs + 2 * tally (pick N R allItems) xs ≤
    tally (takeItem M allItems) xs + tally (takeItem N allItems) xs +
      tally (pick M R (fun y => ¬ C y)) xs + tally (pick N R (fun y => ¬ C y)) xs +
      2 * sizeOfMask C xs := by
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    specialize ih (fun u y a h => agree u y (x::a) (by simp [h]))
    have m := inside M R C x t
    have n := inside N R C x t
    specialize agree t x [] rfl
    simp only [tally, agree]
    by_cases a : takeItem M allItems x t <;> by_cases b : takeItem N allItems x t <;>
      by_cases c : C x <;> simp [a,b,c,agree] at m n ⊢ <;> grind

/-- If the two greedy scans agree after contracting R and deleting C,
their original symmetric difference is at most twice the mark count.
We only need rank upper bounds on R. -/
theorem twice (M N : Rank α) (R C : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (rm : M.r R ≤ sizeOfMask R xs) (rn : N.r R ≤ sizeOfMask R xs)
    (agree : ∀ t x a, xs = a ++ x::t →
      (pick M R (fun y => ¬ C y) x t ↔ pick N R (fun y => ¬ C y) x t)) :
    tally (fun x t => ¬ (takeItem M allItems x t ↔ takeItem N allItems x t)) xs ≤
      2 * (sizeOfMask R xs + sizeOfMask C xs) := by
  have count (L : Rank α) :
      L.r R + tally (pick L R allItems) xs = tally (takeItem L allItems) xs ∧
      tally (pick L R (fun y => ¬ C y)) xs ≤ tally (pick L R allItems) xs := by
    have a := total L R allItems xs
    have b := total L R (fun y => ¬ C y) xs
    have c := LaminarScreen.rankMono L xs full
      (U := pool R (fun y => ¬ C y) xs) (V := pool R allItems xs)
      (by unfold Sub pool seen allItems; grind)
    rw [greedy_rank, ← show pool R allItems xs = seen allItems xs by
      funext x; simp [pool,seen,allItems,full]]
    omega
  have := charge M N R C xs agree
  have m := count M
  have n := count N
  omega

end LinearMatroid.LiveCycles
