import LinearMatroid.RankBand

/-! Two local rank arguments for records of a row permutation.
A mask can contain parallel copies of names as separate row labels. -/
namespace LinearMatroid.ProfileRecords
open Classical Freeze
noncomputable section
variable {α : Type}

/-- Later accepted rows cannot undo a record. The list is in scan order. -/
def SafeTail (M : Rank α) (x : α) (A : Mask α) : List α → Prop
  | [] => True
  | y :: ys => M.r (add x A) < M.r (add y (add x A)) ∧
      SafeTail M x (add y A) ys

theorem protect (M : Rank α) (x : α) (A : Mask α) (ys : List α)
    (win : M.r A < M.r (add x A)) (safe : SafeTail M x A ys) :
    let D := fun y => A y ∨ y ∈ ys
    M.r D < M.r (add x D) := by
  induction ys generalizing A with
  | nil => simpa using win
  | cons y ys ih =>
    obtain ⟨p,q⟩ := safe
    have eq : add y (add x A) = add x (add y A) := by funext i; simp [add,or_left_comm]
    rw [eq] at p
    have := M.step y A
    have a := ih (add y A) (by omega) q
    have e : (fun i => A i ∨ i ∈ y :: ys) = (fun i => add y A i ∨ i ∈ ys) := by
      funext i; simp only [List.mem_cons,add,or_assoc,or_left_comm]
    dsimp only
    rw [e]
    exact a

/-- If every remaining row raises rank even over all the others
and the cheaper prefix, the full group adds its size over the prefix. -/
theorem simultaneous (M : Rank α) (P : Mask α) (ys : List α)
    (nd : ys.Nodup)
    (all : ∀ y ∈ ys, let A := fun i => P i ∨ (i ∈ ys ∧ i ≠ y)
                     M.r A < M.r (add y A)) :
    M.r (fun i => P i ∨ i ∈ ys) = M.r P + ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ny,d⟩ := List.nodup_cons.mp nd
    have a := ih d (by
      intro x m
      apply Rank.smaller _ (all x (by simp [m]))
      intro i h
      exact h.imp_right (fun p => ⟨List.mem_cons_of_mem _ p.1,p.2⟩))
    let D := fun i => P i ∨ i ∈ ys
    have eq : (fun i => P i ∨ (i ∈ y :: ys ∧ i ≠ y)) = D := by
      funext i; unfold D
      by_cases h : i = y
      · subst i; simp [ny]
      simp [h]
    have b := all y (by simp)
    simp only [eq] at b
    have c : (fun i => P i ∨ i ∈ y :: ys) = add y D := by
      funext i; simp only [List.mem_cons,add,D,or_left_comm]
    rw [c,List.length_cons]
    have := M.step y D
    change M.r D = _ at a
    omega

end
end LinearMatroid.ProfileRecords
