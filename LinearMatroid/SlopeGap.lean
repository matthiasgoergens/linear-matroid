import Std

/-! A short overlap of two integer affine patches forces the full
denominator of the slope into the gradient jump. -/
namespace LinearMatroid.SlopeGap

/-- A, B are the two marginal drops. The displacement is
((m+1)k, -mk). The error is the change in the gap between patches. -/
theorem denominator (m k A B err : Nat) (pos : 0 < A) (long : err < k)
    (left : (m+1)*k*A ≤ m*k*B + err)
    (right : m*k*B ≤ (m+1)*k*A + err) : m ≤ A := by
  have eq : (m+1)*A = m*B := by
    rw [Nat.mul_right_comm (m+1) k A, Nat.mul_right_comm m k B] at left right
    rcases Nat.lt_trichotomy ((m+1)*A) (m*B) with h|h|h
    · have := Nat.mul_le_mul_right k h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right k h
      rw [Nat.succ_mul] at this
      omega
  rw [Nat.succ_mul] at eq
  have h : A < B := by
    apply Nat.lt_of_not_ge
    intro t
    have := Nat.mul_le_mul_left m t
    omega
  have z := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at z
  omega

/-- Compare the changes in the two patches. The four heights are
the values at the shifted start and end of the diagonal segment. -/
theorem impossible (m k C a b c d l₀ l₁ h₀ h₁ err : Nat)
    (small : C < m) (cost : a ≤ C) (strict : c < a) (mono : d ≤ b)
    (long : err < k) (start : l₀ ≤ h₀) (finish : l₁ ≤ h₁)
    (near₀ : h₀ ≤ l₀ + err) (near₁ : h₁ ≤ l₁ + err)
    (lower : l₁ + m*k*b = l₀ + (m+1)*k*a)
    (upper : h₁ + m*k*d = h₀ + (m+1)*k*c) : False := by
  have u := Nat.mul_le_mul_left ((m+1)*k) (Nat.le_of_lt strict)
  have v := Nat.mul_le_mul_left (m*k) mono
  have z : m ≤ a-c := by
    apply denominator m k _ (b-d) err (by omega) long <;>
      rw [Nat.mul_sub,Nat.mul_sub] <;> omega
  omega

end LinearMatroid.SlopeGap
