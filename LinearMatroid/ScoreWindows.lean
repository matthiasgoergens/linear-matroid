import LinearMatroid.MaskEntropy

/-! Local inequalities for the variable-width score windows. -/
namespace LinearMatroid.ScoreWindows
open Classical LocalOrder Freeze
variable {α : Type}

/-- The two cuts U and V=U △ X pay for X. Apply to the connectivity
function in the active minor, with complements in its own universe. -/
theorem xor_bound (l : Mask α → Nat)
    (sym : ∀ A, l (fun x => ¬ A x) = l A)
    (sub : ∀ A B, l (fun x => A x ∧ B x) + l (join A B) ≤ l A + l B)
    (U V : Mask α) :
    l (fun x => (U x ∧ ¬ V x) ∨ (V x ∧ ¬ U x)) ≤ l U + l V := by
  have a := sub U (fun x => ¬ V x)
  rw [sym V, ← sym (join U (fun x => ¬ V x))] at a
  have eq : (fun x => ¬ join U (fun x => ¬ V x) x) = (fun x => V x ∧ ¬ U x) := by
    funext x
    simp [join, and_comm]
  rw [eq] at a
  have b := sub (fun x => U x ∧ ¬ V x) (fun x => V x ∧ ¬ U x)
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans b a)

/-- Width t a_D / 96 and the weighted count inequality bound the
signed correction to the unperturbed score gap. -/
theorem perturb (fG fH change : Rat) (pos : 0 ≤ fH)
    (price : 96*change ≤ 24*(fG+fH)) :
    4*(fG-fH+change) ≤ 5*fG := by grind

theorem active (err lo hi K meanCut meanSlack : Rat)
    (nn : 0 ≤ lo ∧ 0 ≤ hi)
    (predict : err ≤ 2*lo + 2*hi + 3*K)
    (fair : K ≤ 2*meanCut) (identity : meanCut = 2*meanSlack-lo-hi) :
    err ≤ 12*meanSlack := by grind

/-- One change from deletion to contraction removes at most one
winner from the free scan. The full list may include frozen labels. -/
theorem fix_one (M : Rank α) (C A : Mask α) (x : α) (xs : List α) :
    tally (pick M (add x C) A) xs ≤ tally (pick M C A) xs ∧
    tally (pick M C A) xs ≤ tally (pick M (add x C) A) xs + 1 := by
  have inc : Sub C (add x C) := fun _ h => Or.inr h
  refine ⟨marginal M inc A xs, ?_⟩
  have a := total M C A xs
  have b := total M (add x C) A xs
  have eq : pool (add x C) A xs = add x (pool C A xs) := by
    funext y
    simp [pool,add,or_assoc]
  rw [eq] at b
  have := M.step x (pool C A xs)
  have := M.step x C
  omega

end LinearMatroid.ScoreWindows
