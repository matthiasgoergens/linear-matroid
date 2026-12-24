import LinearMatroid.Freeze

/-! The tail of a planned pivot gains at most one new winner, even
when either endpoint was previously constrained to the opposite side. -/
namespace LinearMatroid.PivotPlan
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- C contains the incoming outsider x and the common contractions.
The outgoing row b may or may not have been forced. On the other
active labels Y, old greedy tests condition on a subset of C+b and
the earlier Y. -/
theorem tail (M : Rank α) (C Y : Mask α) (b : α) (old : α → List α → Prop)
    (xs : List α)
    (before : ∀ y t, pick M (add b C) Y y t → old y t) :
    tally (fun y t => pick M C Y y t ∧ ¬ old y t) xs ≤ 1 := by
  have h (ys : List α) :
      tally (fun y t => pick M C Y y t ∧ ¬ old y t) ys +
      tally (pick M (add b C) Y) ys ≤ tally (pick M C Y) ys := by
    induction ys with
    | nil => simp [tally]
    | cons y ys ih =>
      have a := before y ys
      have d : pick M (add b C) Y y ys → pick M C Y y ys :=
        fun p => ⟨p.1, Rank.smaller (fun _ q => q.imp_left Or.inr) p.2⟩
      simp only [tally]
      grind
  have p := total M C Y xs
  have q := total M (add b C) Y xs
  rw [show pool (add b C) Y xs = add b (pool C Y xs) by
    funext y; simp [pool,add,or_assoc]] at q
  have := M.step b C
  have := M.step b (pool C Y xs)
  have := h xs
  omega

/-- Use a hypothetical cover of the failed tests. Good pivots transfer
their tail exactly. Each charged pivot spends one cover label and can
spoil its own recommendation and one subsequent prediction. -/
inductive Ledger : Nat → Nat → Prop
  | stop (c : Nat) : Ledger c 0
  | good {c e f} : Ledger c e → f ≤ e → Ledger c f
  | charged {c d e f} : Ledger d e → d < c → f ≤ e+2 → Ledger c f

theorem errors {c e f : Nat} (plan : Ledger c e) (initial : f ≤ e+c) : f ≤ 3*c := by
  suffices e ≤ 2*c by omega
  clear initial
  induction plan with
  | stop => omega
  | good => omega
  | charged => omega

/-- For b cheaper than x, a prefix omitting b sees no competitor
for b. A prefix meeting an alternative outsider contains every
alternative row, so x and b span one another over the remaining prefix.
The lifted prefix count equals the original rank in all cases. -/
theorem separated (M : Rank α) (A : Mask α) (b x : α) (hasB hasX early : Prop)
    (order : hasX → hasB) (blocked : ¬ hasB → early)
    (fresh : early → M.r A < M.r (add x A) ∧ M.r A < M.r (add b A))
    (late : ¬ early → M.r (add b A) = M.r (add x A))
    (both : hasX → M.r (add b (add x A)) = M.r (add x A)) :
    M.r (if hasB then add b (if hasX then add x A else A) else A) + 1 =
      M.r (add x A) + (if hasB then 1 else 0) := by
  have := M.step b A
  have := M.step x A
  by_cases h : hasB <;> by_cases k : hasX <;> simp [h,k] <;> grind

end
end LinearMatroid.PivotPlan
