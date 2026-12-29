import LinearMatroid.ReleaseQueues

/-! Truncating a projected search to tolerate missing witnesses. -/
namespace LinearMatroid.RankBand
open LocalOrder Freeze Classical
noncomputable section
variable {α : Type}

theorem mono (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {A B : Mask α} (h : Sub A B) : M.r A ≤ M.r B := by
  have := RankPath.count M xs full h
  omega

/-- Omitting k greedy winners lowers the retained rank by at most k.
This applies to any price prefix, with arbitrary fixed contractions. -/
theorem omitted (M : Rank α) (C D : Mask α) (t : List α) :
    M.r (pool C (fun _ => True) t) ≤ M.r (pool C D t) +
      tally (fun x s => pick M C (fun _ => True) x s ∧ ¬ D x) t := by
  rw [← total, ← total, Nat.add_assoc]
  apply Nat.add_le_add_left
  induction t with
  | nil => simp [tally]
  | cons x t ih =>
    have imp : pick M C (fun _ => True) x t → D x → pick M C D x t :=
      fun p d => ⟨d, Rank.smaller (fun _ h => Or.imp_right
        (fun a => ⟨a.1,trivial⟩) h) p.2⟩
    simp only [tally]
    split <;> split <;> split <;> first | omega | grind

/-- Every earlier row is safe if the retained prefix before each
losing row has already reached the target. -/
theorem safe (M : Rank α) (C D : Mask α) (x : α) (t : List α)
    (goal : Nat) (early : M.r (pool C D t) < goal)
    (loss : ¬ takeItem M (fun _ => True) x t →
      goal + tally (fun y s => pick M C (fun _ => True) y s ∧ ¬ D y) t ≤
        M.r (pool C (fun _ => True) t)) :
    takeItem M (fun _ => True) x t := by
  apply Classical.byContradiction
  intro h
  have := loss h
  have := omitted M C D t
  omega

/-- Omitted labels can instead be added in advance. After saturation,
the residual bill is at most their rank over the known prefix. -/
theorem advance (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A P U : Mask α) (le : Sub A P) (cap : Nat)
    (hit : cap ≤ M.r (join P U)) :
    cap ≤ M.r P + (M.r (join A U) - M.r A) := by
  have := dr M xs full le U
  omega

/-- Once the local threshold is met, bound every projected greedy
win in the remaining expensive part, including all outsider wins. -/
theorem remaining (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C D : Mask α) (hi lo : List α) (cap k : Nat)
    (hit : cap ≤ M.r (pool C D lo) + k)
    (top : M.r (pool C (fun _ => True) (hi ++ lo)) ≤ cap) :
    tally (pick M C (fun _ => True)) (hi ++ lo) ≤
      tally (pick M C (fun _ => True)) lo + k := by
  have sub : Sub (pool C D lo) (pool C (fun _ => True) lo) :=
    fun _ h => Or.imp_right (fun a => ⟨a.1,trivial⟩) h
  have := mono M xs full sub
  rw [← total] at top
  have := total M C (fun _ => True) lo
  omega

theorem band (cut misses hidden winners : Nat)
    (safePrefix : cut ≤ winners)
    (tail : winners - cut ≤ misses + hidden) :
    winners ∈ List.range' cut (misses + hidden + 1) := by
  rw [List.mem_range']
  refine ⟨winners - cut, ?_⟩
  rw [Nat.one_mul]
  omega

end
end LinearMatroid.RankBand
