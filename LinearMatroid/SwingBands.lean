import LinearMatroid.SwingBudget

/-! Counting possible expensive subsequences inside a sampled block. -/
namespace LinearMatroid.SwingBands
open PermCount SwingInsert SwingBudget

/-- Number of r-element supports in a block of b labels. -/
def supports : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | b+1, r+1 => supports b r + supports b (r+1)

theorem supportBound (b r : Nat) : supports b r * fact r ≤ b^r := by
  induction b generalizing r with
  | zero => cases r <;> simp [supports,fact]
  | succ b ih =>
    cases r with
    | zero => simp [supports,fact]
    | succ r =>
      have bin : b^(r+1) + (r+1)*b^r ≤ (b+1)^(r+1) := by
        induction r with
        | zero => simp
        | succ r step =>
          have up := Nat.mul_le_mul_right (b+1) step
          rw [← Nat.pow_succ] at up
          refine Nat.le_trans ?_ up
          rw [Nat.mul_add _ b 1,Nat.mul_one,Nat.add_mul _ _ b,Nat.mul_assoc (r+1),
            ← Nat.pow_succ,← Nat.pow_succ,Nat.succ_mul (r+1)]
          simp only [Nat.succ_eq_add_one]; omega
      rw [supports,Nat.add_mul]
      apply Nat.le_trans _ bin
      rw [Nat.add_comm]
      apply Nat.add_le_add (ih (r+1))
      rw [fact,Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih r)

/-- A uniform bound on choices for the final label is enough.
The 0/1 multiplier indicates an uncovered last label. -/
theorem orders {α : Type} [DecidableEq α] (w : List α → α → Nat)
    (s : Nat) (V : List α)
    (avg : ∀ xs : List α, xs ⊆ V → xs.Nodup → (xs.map (w xs)).sum ≤ s)
    (nd : V.Nodup) :
    mass w V.length V ≤ s^V.length :=
  fixedMass w s V avg _ _ (by simp) nd rfl

/-- Cleared union bound after conditioning on the sampled block.
Above six times the square root of b*s, the tail is at most 4^(-r). -/
theorem tail (b s r : Nat) (big : 36*b*s ≤ r*r) :
    4^r * (supports b r * s^r) ≤ fact r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < fact r by
    clear big
    induction r with
    | zero => decide
    | succ r ih => exact Nat.mul_pos (Nat.succ_pos _) ih)
  calc
    _ = 4^r * s^r * (supports b r * fact r) := by ac_rfl
    _ ≤ 4^r * s^r * b^r := Nat.mul_le_mul_left _ (supportBound b r)
    _ ≤ fact r * fact r := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^r * 3^r from
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      calc
        _ = (36*b*s)^r := by
          rw [show 36 = 3*3*4 by decide]
          simp only [Nat.mul_pow]
          ac_rfl
        _ ≤ (r*r)^r := Nat.pow_le_pow_left big r
        _ = r^r * r^r := Nat.mul_pow _ _ _
        _ ≤ (3^r * fact r)*(3^r * fact r) :=
          Nat.mul_le_mul (pow_le_fact r) (pow_le_fact r)
        _ = _ := by ac_rfl

/-- Stage j uses rate 2^j. At most one quarter of its volume
plus an additive error is passed to the next stage. -/
theorem stage (w m next err rest future : Nat)
    (pass : 4*next ≤ m + 4*err)
    (ih : rest ≤ 2*(2*w)*next + future) :
    w*m + rest ≤ 2*w*m + 4*w*err + future := by
  have h := Nat.mul_le_mul_left w pass
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm w 4] at h ih ⊢
  omega

end LinearMatroid.SwingBands
