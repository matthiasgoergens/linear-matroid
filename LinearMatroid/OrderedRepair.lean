import LinearMatroid.DiagonalRepair

/-! One solved order, one ordered sample pair, one residual. -/
namespace LinearMatroid.OrderedRepair

/-- With R first, P consists of restriction winners on R. Z consists
of contraction losers on T. Both opposing sample tasks have rank k. -/
theorem pools (rR rT rE nR nT k : Nat)
    (lr : rR ≤ rE) (lt : rT ≤ rE) (right : rT ≤ nT)
    (left : rR ≤ nR) (cut : rR+rT = rE+k) :
    rR - (rE-rT) = k ∧ (nT-(rE-rR)) - (nT-rT) = k ∧
    rR + (nT-(rE-rR)) ≤ nR+nT := by omega

/-- Each route at depth j is a list of ordered slices. The next bit
chooses the ordered sample pair at every node, or all residuals. -/
theorem routeCount (count : Nat → Nat) (root : count 0 ≤ 1)
    (step : ∀ j, count (j+1) ≤ count j + count j) (j : Nat) :
    count j ≤ 2^j := by
  induction j with
  | zero => simpa using root
  | succ j ih => rw [Nat.pow_succ]; have := step j; omega

/-- Rank and size bounds are in common units, e.g. expectations after
clearing a denominator. No unsampled holes outside P and Z. -/
theorem split (D P Z n left right samples k : Nat)
    (size : P+Z ≤ n) (rate : D*samples ≤ P+Z)
    (a : left ≤ D*k) (b : right ≤ D*k) :
    D*samples ≤ n ∧ left+right ≤ 2*D*k := by
  rw [Nat.mul_assoc]
  omega

theorem volume (A D J W S T : Nat → Nat) (B : Nat)
    (root : A 0 * W 0 ≤ B)
    (incoming : ∀ j, W (j+1) ≤ S j + T j)
    (sample : ∀ j, D j * S j ≤ W j)
    (residual : ∀ j, T j ≤ 2 * D j * (2^j * J j))
    (rate : ∀ j, 2 * A (j+1) ≤ A j * D j)
    (profile : ∀ j, 2 * A (j+1) * (2 * D j * (2^j * J j)) ≤ B)
    (j : Nat) : A j * W j ≤ B := by
  induction j with
  | zero => exact root
  | succ j ih =>
    have s : 2 * (A (j+1) * S j) ≤ B := by
      rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (rate j))
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (sample j)) ih
    have t : 2 * (A (j+1) * T j) ≤ B := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (residual j)) (profile j)
    have a := Nat.mul_le_mul_left (A (j+1)) (incoming j)
    rw [Nat.mul_add] at a
    omega

end LinearMatroid.OrderedRepair
