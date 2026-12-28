import LinearMatroid.Freeze

/-! The rank cost of exceptions in the comparison packing decoder. -/
namespace LinearMatroid.ProbePacking
open Classical Freeze
variable {α : Type}

/-- A residue in the scan is charged only if it raises rank without
the advice. Prefixes include both earlier anchors and decoded reserves. -/
inductive Scan (M : Rank α) (D : Mask α) : Mask α → Nat → Prop where
  | stop (P) : Scan M D P 0
  | step {P Q : Mask α} {k : Nat} (grow : Sub P Q)
      (rest : Scan M D Q k) : Scan M D P k
  | hit {P : Mask α} {k : Nat} (x : α)
      (fresh : M.r P < M.r (add x P))
      (covered : M.r (add x (join P D)) ≤ M.r (join P D))
      (rest : Scan M D (add x P) k) : Scan M D P (k+1)

theorem budget (M : Rank α) (D P : Mask α) (k : Nat)
    (xs : List α) (full : ∀ x, x ∈ xs) (scan : Scan M D P k) :
    k + M.r P ≤ M.r (join P D) := by
  induction scan with
  | stop P =>
    have eq := LocalOrder.total M P D xs
    rw [show LocalOrder.pool P D xs = join P D by funext x; simp [LocalOrder.pool,join,seen,full]] at eq
    omega
  | step grow _ ih =>
    have := dr M xs full grow D
    omega
  | @hit P k x fresh covered _ ih =>
    rw [show join (add x P) D = add x (join P D) by funext i; simp [join,add,or_assoc]] at ih
    omega

/-- A probe rejected in the synthetic order is spanned early with
advice, but still independent at its decoding step without advice. -/
theorem rejected (M : Rank α) (x : α) (D Q P U : Mask α)
    (earlier : Sub Q (join P D)) (less : Sub P U)
    (loses : M.r (add x Q) ≤ M.r Q)
    (pending : M.r U < M.r (add x U)) :
    M.r P < M.r (add x P) ∧ M.r (add x (join P D)) ≤ M.r (join P D) :=
  ⟨Rank.smaller less pending, Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge loses (Rank.smaller earlier h))⟩

/-- Every uncharged step is forced to be a reserve if spanned, and
forced to be outside otherwise. -/
theorem decode (reserved fresh : Prop) (outside : ¬ reserved → fresh) :
    reserved ↔ ¬ fresh ∨ (fresh ∧ reserved) := by grind

/-- A pilot row still winning after the successful probes move
earlier must already have won in the synthetic scan. -/
theorem survives (M : Rank α) (x : α) (before after : Mask α)
    (moves : Sub before after) (win : M.r after < M.r (add x after)) :
    M.r before < M.r (add x before) := Rank.smaller moves win

end LinearMatroid.ProbePacking
