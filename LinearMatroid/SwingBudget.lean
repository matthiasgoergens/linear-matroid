import LinearMatroid.SwingInsert

/-! Random admission and backwards weights for hidden exceptions.
All expectations are represented by sums with denominators cleared. -/
namespace LinearMatroid.SwingBudget
open PermCount SwingInsert

/-- Survival after t fair-to-weighted continuation tests. Each test
at i has λ+i successful tickets out of λ+i+1. -/
def tickets (lam : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | i+1 =>
    let p := tickets lam i
    (p.1 * (lam+i), p.2 * (lam+i+1))

theorem survival (lam t : Nat) :
    (tickets lam t).1 * (lam+t) = (tickets lam t).2 * lam := by
  induction t with
  | zero => simp [tickets]
  | succ t ih =>
    simp only [tickets,← Nat.add_assoc]
    rw [ih]
    ac_rfl

/-- A skipped label costs λ in later work. In expectation this
exactly equals the score charged on admission. -/
theorem balance (lam t : Nat) :
    ((tickets lam t).2 - (tickets lam t).1)*lam =
      (tickets lam t).1*t := by
  have h := survival lam t
  rw [Nat.mul_add] at h
  rw [Nat.sub_mul]
  omega

theorem cap (lam t : Nat) :
    (tickets lam t).1*t ≤ (tickets lam t).2*lam := by
  rw [← balance]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- For local profiles we have a fixed bound on the sum of the
multipliers, rather than on their mean. -/
theorem fixedMass {α : Type} [DecidableEq α] (w : List α → α → Nat)
    (B : Nat) (V : List α)
    (avg : ∀ xs : List α, xs ⊆ V → xs.Nodup → (xs.map (w xs)).sum ≤ B)
    (j : Nat) (xs : List α) (s : xs ⊆ V) (nd : xs.Nodup) (l : xs.length = j) :
    mass w j xs ≤ B^j := by
  induction j generalizing xs with
  | zero => simp [mass]
  | succ j ih =>
    rw [mass]
    refine Nat.le_trans (sum_le xs _ (fun x => w xs x * B^j) ?_) ?_
    · intro x h
      exact Nat.mul_le_mul_left _ (ih _ (fun _ a => s (List.erase_subset a)) (nd.erase _)
        (by rw [List.length_erase_of_mem h,l]; omega))
    rw [scale,Nat.pow_succ,Nat.mul_comm (B^j)]
    exact Nat.mul_le_mul_right _ (avg xs s nd)

/-- Score masked arrivals in the full permutation, giving unit
weight to absent labels. Sum over all masks before taking a maximum. -/
theorem allMasks {α β : Type} [DecidableEq α] (V : List α) (nd : V.Nodup)
    (rs : List β) (cnt : rs.length ≤ 2^V.length) (C : Nat)
    (w : β → List α → α → Nat)
    (avg : ∀ r ∈ rs, ∀ xs : List α, xs ⊆ V → xs.Nodup →
      (xs.map (w r xs)).sum ≤ C*V.length) :
    (rs.map fun r => mass (w r) V.length V).sum ≤
      (2*(C*3))^V.length * fact V.length := by
  refine masks rs _ (C*3) V.length cnt ?_
  intro r hr
  refine Nat.le_trans (fixedMass (w r) _ V (avg r hr) _ V (by simp) nd rfl) ?_
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (pow_le_fact _)

end LinearMatroid.SwingBudget
