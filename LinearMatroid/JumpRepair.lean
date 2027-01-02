import LinearMatroid.DiagonalRepair

/-! Bundled samples advance two stages, residuals one. -/
namespace LinearMatroid.JumpRepair

/-- The test cut is arbitrary and fixed throughout the recursion. -/
theorem charge (C : Nat → Nat) (K : Nat) (root : C 0 ≤ K)
    (first : C 1 ≤ K) (step : ∀ j, C (j+2) ≤ C (j+1) + 2*C j)
    (j : Nat) : C j ≤ 2^j*K := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => simpa using root
    | 1 => simp; omega
    | j+2 =>
      have a := ih j (by omega)
      have b := ih (j+1) (by omega)
      have c := step j
      simp only [Nat.pow_succ, Nat.mul_right_comm _ 2 K] at b ⊢
      omega

/-- All expected sizes may be scaled by a common denominator.
A is the reciprocal volume allowance, d the inverse sample rate.
S and R record outgoing mass indexed by source stage. -/
theorem volume (A d K W S R : Nat → Nat) (B : Nat)
    (root : A 0 * W 0 ≤ B) (first : W 1 ≤ R 0)
    (incoming : ∀ j, W (j+2) ≤ S j + R (j+1))
    (sample : ∀ j, d j * S j ≤ W j)
    (residual : ∀ j, R j ≤ 8 * 2^j * K j * d j)
    (rate : ∀ j, 2 * A (j+2) ≤ A j * d j)
    (profile : ∀ j, 2 * A (j+1) * (8 * 2^j * K j * d j) ≤ B)
    (j : Nat) : A j * W j ≤ B := by
  have r (i : Nat) : 2 * (A (i+1) * R i) ≤ B := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (residual i)) (profile i)
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact root
    | 1 =>
      have a := Nat.mul_le_mul_left (A 1) first
      have b : 2 * (A 1 * R 0) ≤ B := r 0
      omega
    | j+2 =>
      have s : 2 * (A (j+2) * S j) ≤ B := by
        rw [← Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_right _ (rate j))
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (sample j)) (ih j (by omega))
      have a := Nat.mul_le_mul_left (A (j+2)) (incoming j)
      rw [Nat.mul_add] at a
      have b : 2 * (A (j+2) * R (j+1)) ≤ B := r (j+1)
      omega

/-- Tangent estimate with denominators cleared. q stands for √z. -/
theorem tangent (j q c : Rat) : 16*j*c*q ≤ 64*q*q + c*c*j*j := by
  have sq : 0 ≤ (c*j-8*q)*(c*j-8*q) := by
    by_cases a : 0 ≤ c*j-8*q
    · exact Rat.mul_nonneg a a
    · have b : 0 ≤ 8*q-c*j := by grind
      have hsq := Rat.mul_nonneg b b
      grind
  grind

/-- A coefficient below √24 forces a harmonic loss in the normalized potential.
The slack assumption absorbs the additive constant for all late stages. -/
theorem descent (j q c z next D gap : Rat) (pos : 0 ≤ j)
    (sq : q*q = z) (step : 2*(next-z) + 3*j/2 ≤ c*q+D)
    (slack : 16*D + gap*j ≤ (24-c*c)*j) :
    32*j*next + gap*j*j ≤ 32*(j+2)*z := by
  have a := Rat.mul_le_mul_of_nonneg_left step pos
  have b := Rat.mul_le_mul_of_nonneg_left slack pos
  have t := tangent j q c
  have e := congrArg (fun x => 64*x) sq
  grind

end LinearMatroid.JumpRepair
