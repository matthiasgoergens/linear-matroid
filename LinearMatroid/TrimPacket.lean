import LinearMatroid.HiddenHierarchy

/-! A packet can be advanced past its removed labels by contracting
them once. The false-loss charge is global, even for overlapping packets. -/
namespace LinearMatroid.TrimPacket
open LocalOrder Classical
noncomputable section
variable {α : Type}

/-- All tested predecessors lie either in the common reserve R
or in the true cheaper suffix. -/
theorem falseLoss (M : Rank α) (R : Mask α) (A : α → List α → Mask α)
    (sound : ∀ x t, Sub (A x t) (pool R allItems t))
    (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => takeItem M allItems x t ∧
      M.r (add x (A x t)) ≤ M.r (A x t)) xs ≤ M.r R := by
  have bound (ys : List α) :
      tally (fun x t => takeItem M allItems x t ∧
        M.r (add x (A x t)) ≤ M.r (A x t)) ys +
        tally (pick M R allItems) ys ≤ tally (takeItem M allItems) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have h : pick M R allItems x t → takeItem M allItems x t :=
        fun p => ⟨trivial,Rank.smaller (fun _ h => Or.inr h) p.2⟩
      have g : pick M R allItems x t → M.r (A x t) < M.r (add x (A x t)) :=
        fun p => Rank.smaller (sound x t) p.2
      simp only [tally]
      grind
  have h := bound xs
  have g := total M R allItems xs
  have a : seen allItems xs = allItems := by funext y; simp [seen,full,allItems]
  have b : pool R allItems xs = allItems := by funext y; simp [pool,a,allItems]
  rw [greedy_rank,a] at h
  rw [b] at g
  omega

/-- Every packet used in a local rule is available when its untrimmed
part is earlier than the target. -/
theorem covered (M : Rank α) (x : α) (D R S : Mask α) (packet : α → Mask α)
    (early : α → Prop) (active : Mask α)
    (ready : ∀ y, S y → ∀ z, packet y z → ¬R z → early z)
    (contains : ∀ y, S y → (∀ z, packet y z → ¬R z → early z) →
      Sub (packet y) active)
    (known : Sub D active)
    (rule : let U : Mask α := fun z => D z ∨ ∃ y, S y ∧ packet y z
            M.r (add x U) ≤ M.r U) :
    M.r (add x active) ≤ M.r active := by
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_lt_of_ge rule
  apply Rank.smaller _ h
  intro z hz
  rcases hz with a | ⟨y,hy,hz⟩
  · exact known z a
  · exact contains y hy (ready y hy) z hz

open Freeze

/-- A representative can replace a packet even with an arbitrary
background. Thus one replacement preserves all subsequent span tests. -/
theorem replaceBasis (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B P A : Mask α) (sub : Sub B P) (eq : M.r B = M.r P) :
    M.r (join B A) = M.r (join P A) := by
  have := dr M xs full sub A
  have := HiddenHierarchy.mono M xs full (show Sub (join B A) (join P A)
    from fun x h => Or.imp (sub x) id h)
  omega

/-- Late representatives independent over an earlier core K fit
in the rank allowance for the late part of the packet over K. -/
theorem lateRank (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (K B P : Mask α) (b : Nat) (sub : Sub B P)
    (indep : M.r K + sizeOfMask B xs = M.r (join K B))
    (budget : M.r (join K P) ≤ M.r K + b) :
    sizeOfMask B xs ≤ b := by
  have := HiddenHierarchy.mono M xs full (show Sub (join K B) (join K P)
    from fun x h => Or.imp id (sub x) h)
  omega

end
end LinearMatroid.TrimPacket
