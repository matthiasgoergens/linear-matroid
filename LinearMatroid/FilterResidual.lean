import LinearMatroid.PartialStep

/-! Rank deficit of a fresh sample of the survivors. Descending
lists, so the cheaper predecessors are in the tail. -/
namespace LinearMatroid.FilterResidual
open Classical
noncomputable section
variable {α : Type}

/-- Discarding labels can cost only sampled winners that were discarded. -/
theorem transfer (M : Rank α) (K T : Mask α) (xs : List α) (full : ∀ i, i ∈ xs) :
    M.r T ≤ M.r (fun i => T i ∧ K i) +
      tally (fun i t => takeItem M T i t ∧ ¬ K i) xs := by
  have f (A : Mask α) : tally (takeItem M A) xs = M.r A := by
    rw [greedy_rank,show seen A xs = A by funext i; simp [seen,full]]
  rw [← f T, ← f (fun i => T i ∧ K i)]
  clear f full
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    have keep : takeItem M T i t → K i → takeItem M (fun j => T j ∧ K j) i t :=
      fun w k => restrict_take (fun _ h => h.1) ⟨w.1,k⟩ w
    simp only [tally]
    grind

/-- A two-basis problem formed from independent sublists of two halves.
Here k is the rank in the ambient survivor set. -/
theorem counts (k l r m a : Nat)
    (fits : l+r ≤ m) (err : 2*k ≤ l+r+2*a) :
    2*k-(l+r) ≤ 2*a ∧ m-(l+r)+2*k ≤ m+2*a := by omega

end

/-- For independent samples, conditional on all coins except those at
the tested label. The term on the left counts an actual sampled winner
missing from the first survivor list. -/
def miss (a b t : Bool) : Nat := if t && b && !a then 1 else 0

theorem ownCoin (a b : Bool) :
    2 * (miss a b false + miss a b true + miss b a false + miss b a true) =
      (if a = b then 0 else 2) := by
  cases a <;> cases b <;> decide

/-- Average fresh-half deficit and padding losses. D is the mean
symmetric difference. Multiplying by two avoids rational counts. -/
theorem losses (n k z d D j pad del newDef : Rat)
    (sample : z = 2*(k-d)) (missing : j ≤ d+D/4)
    (padded : pad ≤ 2*j) (deleted : del = z-2*k+pad)
    (half : newDef ≤ j+del/2) (small : z ≤ n) :
    pad ≤ 2*d+D/2 ∧ del ≤ D/2 ∧ newDef ≤ d+D/2 ∧ 2*k ≤ n+2*d := by
  grind

/-- If the paid half sample made little progress, its survivors
necessarily have small average fresh-half deficit. -/
theorem smallDef (n z d D V j e : Rat)
    (hn : 0 < n) (hz : z ≤ n) (hv : 0 ≤ V)
    (boundary : D*D ≤ 8*z*V) (transfer : j ≤ d+D/4)
    (small : 2*d+V ≤ e*e*n) (hd : 0 ≤ d)
    (he : 0 < e) (le : e ≤ 1) : j ≤ 2*e*n := by
  have t := Rat.mul_le_mul_of_nonneg_right hz hv
  have u := Rat.mul_le_mul_of_nonneg_left (show V ≤ e*e*n by grind) (show 0 ≤ n by grind)
  have v := Rat.mul_le_mul_of_nonneg_right le (Rat.mul_nonneg (show 0 ≤ e by grind) (show 0 ≤ n by grind))
  have pos := Rat.mul_pos he hn
  have dd : D ≤ 4*e*n := by
    apply Classical.byContradiction
    intro big
    have := Rat.mul_pos (show 0 < D-4*e*n by grind) (show 0 < D+4*e*n by grind)
    have := Rat.mul_pos pos pos
    grind
  grind

end LinearMatroid.FilterResidual
