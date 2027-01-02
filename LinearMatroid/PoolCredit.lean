import LinearMatroid.MassCut

/-! Half-sampling a local pool. Counts are totals over the complete
binary tree of coin outcomes. The scan is cheapest first. -/
namespace LinearMatroid.PoolCredit
open Classical
noncomputable section
variable {α : Type} (Q : Rank α)

structure Bill where
  leaves : Nat
  paid : Nat
  kept : Nat
  finalRank : Nat

def scan : List α → Mask α → Bill
  | [], A => ⟨1,0,0,Q.r A⟩
  | i :: t, A =>
    let a := scan t A
    let b := scan t (add i A)
    ⟨a.leaves+b.leaves, a.paid+b.paid+b.leaves,
     a.kept+b.kept+(if Q.r A < Q.r (add i A) then a.leaves+b.leaves else 0),
     a.finalRank+b.finalRank⟩

theorem accounting (t : List α) (A : Mask α) :
    let s := scan Q t A
    s.leaves = 2^t.length ∧ 2*s.paid = s.leaves*t.length ∧
    s.kept + 2*(s.leaves*Q.r A) = 2*s.finalRank := by
  induction t generalizing A with
  | nil => simp [scan]
  | cons i t ih =>
    obtain ⟨l,p,k⟩ := ih A
    obtain ⟨l',p',k'⟩ := ih (add i A)
    have step := Q.step i A
    simp only [scan,List.length_cons,Nat.pow_succ]
    by_cases h : Q.r A < Q.r (add i A)
    · rw [ite_eq_left h]
      rw [show Q.r (add i A) = Q.r A + 1 by omega, Nat.mul_add,Nat.mul_one] at k'
      grind
    · rw [ite_eq_right h]
      rw [show Q.r (add i A) = Q.r A by omega] at k'
      grind

theorem bound (t : List α) (A : Mask α) (k : Nat) (cap : ∀ S, Q.r S ≤ k) :
    (scan Q t A).finalRank ≤ (scan Q t A).leaves*k := by
  induction t generalizing A with
  | nil => simpa [scan] using cap A
  | cons i t ih =>
    simp only [scan,Nat.add_mul]
    exact Nat.add_le_add (ih A) (ih (add i A))

theorem surplus (t : List α) (A : Mask α) (k : Nat) (cap : ∀ S, Q.r S ≤ k) :
    let s := scan Q t A
    2*(s.paid+s.kept) ≤ s.leaves*(t.length+4*k) := by
  obtain ⟨_,h,u⟩ := accounting Q t A
  have v := bound Q t A k cap
  simp only [Nat.mul_add,Nat.mul_left_comm _ 4]
  omega

/-- A rejected item is real even if the pool includes cheap padding.
Safety is needed only on the given order. -/
theorem real (i : α) (earlier S : Mask α) (winner dummy : Prop)
    (pad : dummy → winner)
    (safe : winner → Q.r earlier < Q.r (add i earlier))
    (sub : Sub S earlier) (reject : Q.r (add i S) ≤ Q.r S) :
    ¬dummy ∧ ¬winner := by
  have h : ¬winner := fun w => Nat.not_lt_of_ge reject (Rank.smaller sub (safe w))
  exact ⟨fun d => h (pad d), h⟩

/-- Charge exact requests to the residual potential, even when an
individual child is larger than the parent. All quantities are means. -/
theorem debit (n x paid kept finalRank residual : Rat)
    (sample : 2*paid = x) (law : kept = 2*finalRank)
    (realReports : residual + x ≤ n + kept) :
    2*(residual+paid) + (x-4*finalRank) ≤ 2*n := by grind

/-- Strict density gap adds across components of the path example. -/
theorem forest (parts : List (Nat × Nat)) (nonempty : parts ≠ [])
    (each : ∀ p ∈ parts, p.1 < 4*p.2) :
    (parts.map Prod.fst).sum < 4*(parts.map Prod.snd).sum := by
  induction parts with
  | nil => contradiction
  | cons p ps ih =>
    have lt := each p (by simp)
    by_cases h : ps = []
    · simpa [h] using lt
    have := ih h (by grind)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem pathCredit (mean missing : Rat) (rank : mean+missing ≤ 16)
    (absent : 16 ≤ 32*missing) : 1 ≤ 63-4*mean := by grind

/-- Select an interval by maximum score. The number of intervals
is fixed and each may encode a different orientation. -/
theorem interval (scores : List Rat) (best : Rat)
    (upper : ∀ x ∈ scores, x ≤ best) :
    scores.sum ≤ (scores.length : Rat)*best := by
  induction scores with
  | nil => simp
  | cons x xs ih =>
    have u := upper x (by simp)
    have v := ih (by grind)
    simp only [List.sum_cons,List.length_cons]
    grind

end
end LinearMatroid.PoolCredit
