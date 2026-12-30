import LinearMatroid.FaceBudget
import LinearMatroid.ReleaseGap

/-! Skipping an arbitrary number of consecutive layout cells. -/
namespace LinearMatroid.GridDefect
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

/-- C is the layout prefix at entry, U the prefix at exit. A is the local
layout basis. The comparison basis fills U to rank in N and lies in M.
It uses W within C, I inside A and J in the rest of the interval.
Only the rank at exit and the rank of J over C have to be charged. -/
theorem skip (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C U A W I J : Mask α) (inside : Sub W C)
    (fills : M.r C + sizeOfMask A xs = M.r U)
    (ind : N.r U ≤ M.r (join (join W J) I)) :
    sizeOfMask A xs + N.r U ≤
      sizeOfMask I xs + M.r U + (M.r (join C J) - M.r C) := by
  have sub : Sub (join W J) (join C J) := fun x h => Or.imp (inside x) id h
  have a := FaceBudget.mono M xs full sub
  have b := total M (join W J) I xs
  rw [show pool (join W J) I xs = join (join W J) I by
    funext x; simp [pool,join,seen,full]] at b
  have small (ys : List α) : tally (pick M (join W J) I) ys ≤ sizeOfMask I ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have h : pick M (join W J) I x t → I x := fun p => p.1
      simp only [tally,sizeOfMask] at *
      grind
  have := small xs
  omega

/-- An atomic cell uses the one-sided release theorem. Refining the
price partition adds only the defects of the two child slices at exit. -/
theorem refine (parent left right out d a b : Nat)
    (p : parent ≤ d) (l : left ≤ a) (r : right ≤ b)
    (triangle : out ≤ parent + left + right) :
    out ≤ d + a + b := by omega

/-- Summation for any choice between the two certificates per segment. -/
theorem charge (rows : List (Nat × Nat × Nat))
    (localBound : ∀ x ∈ rows, x.1 ≤ x.2.1 + x.2.2) :
    (rows.map Prod.fst).sum ≤ (rows.map (fun x => x.2.1 + x.2.2)).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => localBound y (by simp [hy]))
    have := localBound x (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

end
end LinearMatroid.GridDefect
