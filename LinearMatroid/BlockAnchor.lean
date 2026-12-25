import LinearMatroid.LocalOrder

/-! Outside a small interface, deleting an entire block or contracting
any subset of it gives the same decisions on the remaining order. -/
namespace LinearMatroid.BlockAnchor
open Classical LocalOrder
noncomputable section
variable {α : Type}

theorem stable (M : Rank α) (A P : Mask α) (x : α) (t : List α)
    (outside : A x) (prior : ∀ y, P y → ¬ A y)
    (fixed : ¬ (upper M A x t ∧ ¬ lower M A x t)) :
    pick M P A x t ↔ takeItem M allItems x t := by
  obtain ⟨lo,hi⟩ := sandwich M A x t outside
  have mid : lower M A x t → pick M P A x t := by
    intro e
    exact ⟨outside,Rank.smaller (A := pool P A t) (B := pool (fun y => ¬ A y) A t)
      (fun y h => Or.imp (prior y) id h) e.2⟩
  have up : pick M P A x t → upper M A x t := by
    intro e
    exact ⟨outside,Rank.smaller (A := seen A t) (B := pool P A t)
      (fun _ h => Or.inr h) e.2⟩
  grind

/-- A threshold crossing for i at y is precisely a lost greedy jump
of y when i is added to the contracted predecessors. -/
theorem pivot (M : Rank α) (A P : Mask α) (i y : α) (t : List α) (hy : A y) :
    let S := pool P A t
    (M.r S < M.r (add i S) ∧ ¬ M.r (add y S) < M.r (add i (add y S))) ↔
    (pick M P A y t ∧ ¬ pick M (add i P) A y t) := by
  have eq : pool (add i P) A t = add i (pool P A t) := by
    funext z; simp [pool,add,or_assoc]
  let S := pool P A t
  have a := M.step i S
  have b := M.step y S
  have c := M.step i (add y S)
  have f := M.step y (add i S)
  have comm : add y (add i S) = add i (add y S) := by
    funext z; simp [add,or_left_comm]
  rw [comm] at f
  simp only [pick,hy,true_and,eq]
  change ((M.r S < M.r (add i S) ∧ ¬ M.r (add y S) < M.r (add i (add y S))) ↔ M.r S < M.r (add y S) ∧ ¬ M.r (add i S) < M.r (add y (add i S)))
  rw [comm]
  omega

end
end LinearMatroid.BlockAnchor
