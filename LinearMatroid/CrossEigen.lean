import Std

/-! A spectral certificate for the biased three-intersection bound.
We work with twice the polynomial multiplier to avoid fractions. -/
namespace LinearMatroid.CrossRelease

private def quad (w k : Rat) : Rat :=
  (k-1)*(k-2) + 2*w*(k-1)*(k-3) + w*w*(k-2)*(k-3)

private theorem growth (w j : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) (hj : 0 ≤ j) :
    0 ≤ quad w (j+5) ∧ w * quad w (j+6) ≤ quad w (j+5) := by
  have jj := Rat.mul_nonneg hj hj
  have ww := Rat.mul_nonneg lo lo
  have wj := Rat.mul_nonneg lo hj
  have wjj := Rat.mul_nonneg lo jj
  have wwj := Rat.mul_nonneg ww hj
  have wwjj := Rat.mul_nonneg ww jj
  have next : 0 ≤ quad w (j+6) := by unfold quad; grind
  have step := Rat.mul_nonneg (show 0 ≤ 1-3*w by grind) next
  unfold quad at *
  grind

private theorem fifth (w : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) :
    w^5 * quad w 5 ≤ 2*w*w*w := by
  have ww := Rat.mul_nonneg lo lo
  have w2 := Rat.mul_nonneg (show 0 ≤ 1-3*w by grind) (show 0 ≤ 1+3*w by grind)
  have top : quad w 5 ≤ 18 := by unfold quad; grind
  have := Rat.mul_nonneg (Rat.pow_nonneg (n:=5) lo) (show 0 ≤ 18-quad w 5 by grind)
  have := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) lo) (show 0 ≤ 2-18*w*w by grind)
  grind

private theorem tailBound (w : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) (j : Nat) :
    w^(j+5) * quad w ((j : Rat)+5) ≤ 2*w*w*w := by
  induction j with
  | zero => simpa [Rat.zero_add] using fifth w lo hi
  | succ j ih =>
    have hj : (0 : Rat) ≤ j := by exact_mod_cast Nat.zero_le j
    have := Rat.mul_nonneg (Rat.pow_nonneg (n:=j+5) lo)
      (show 0 ≤ quad w ((j : Rat)+5) - w * quad w ((j : Rat)+6) by
        have := (growth w j lo hi hj).2
        grind)
    rw [Nat.succ_add, Rat.pow_succ]
    have e : ((j.succ : Nat) : Rat) + 5 = (j : Rat) + 6 := by
      rw [Nat.succ_eq_add_one, Rat.natCast_add]
      grind
    rw [e]
    grind

private theorem signedPow (w : Rat) (k : Nat) :
    (-w)^k = w^k ∨ (-w)^k = -(w^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ]; grind

private def eig (w : Rat) (k : Nat) : Rat := (-w)^k * quad w k / 2

theorem eigen (w : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) :
    ∃ l : Nat → Rat, l 0 = 1+3*w+3*w*w ∧ (∀ k, -w*w*w ≤ l k) ∧
    ∀ k, w*w*w*l k + 3*w*w*l (k+1) + 3*w*l (k+2) + l (k+3) = 0 := by
  refine ⟨eig w, ?_, ?_, ?_⟩
  · simp [eig,quad]; grind
  · intro k
    have ww := Rat.mul_nonneg lo lo
    have www := Rat.mul_nonneg ww lo
    by_cases small : k < 5
    · have := Rat.mul_nonneg www lo
      have := Rat.mul_nonneg (Rat.mul_nonneg www lo) lo
      have := Rat.mul_nonneg (Rat.mul_nonneg www lo) ww
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [eig,quad] <;> grind
    · obtain ⟨j,rfl⟩ : ∃ j, k = j+5 := ⟨k-5,by omega⟩
      have hj : (0 : Rat) ≤ j := by exact_mod_cast Nat.zero_le j
      have h := (growth w j lo hi hj).1
      have := Rat.mul_nonneg (Rat.pow_nonneg (n:=j+5) lo) h
      have := tailBound w lo hi j
      have sign := signedPow w (j+5)
      unfold eig
      rw [Rat.natCast_add, show ((5 : Nat) : Rat) = 5 by decide]
      rcases sign with hs|hs <;> rw [hs] <;> grind
  · intro k
    unfold eig quad
    simp only [Rat.natCast_add, Rat.pow_succ]
    grind

end LinearMatroid.CrossRelease
