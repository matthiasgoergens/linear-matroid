import LinearMatroid.FilterLaw

/-! Two quotas losing a shared slot, and the return count of a bridge. -/
namespace LinearMatroid.BatchBridge
open FilterLaw

/-- After the switches, stationary A_i and B_i are interleaved in
that order. Which of the two last admissible labels arrives first? -/
theorem race (m a b : Nat) (ha : a ≤ m) (hb : b ≤ m) :
    2*(m+1-a) < 2*(m+1-b)+1 ↔ b ≤ a := by omega

def seats (m a b : Nat) := if b ≤ a then m+1 else m

theorem change (m a b : Nat) :
    (seats m (a+1) b ≠ seats m a b ↔ b = a+1) ∧
    (seats m a (b+1) ≠ seats m a b ↔ a = b) := by
  unfold seats; split <;> split <;> split <;> omega

theorem adjacent (n k : Nat) :
    (k+1)*binom (n+1) (k+1) = (n+1)*binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have := ih 0
      simp only [binom] at *
      omega
    | succ k =>
      have h := ih k
      have g := ih (k+1)
      simp only [binom] at h g ⊢
      grind

def C (n : Nat) := binom (2*n) n

theorem ratio (i : Nat) : (i+1)*C (i+1) = (4*i+2)*C i := by
  unfold C
  rw [show 2*(i+1) = 2*i+1+1 by omega, adjacent]
  have other (n k : Nat) : (n+1)*binom (n+1) k =
      (n+1)*binom n k + k*binom (n+1) k := by
    cases k with
    | zero => simp [binom]
    | succ k =>
      have := adjacent n k
      simp only [binom] at *
      grind
  have := other (2*i) i
  grind

/-- The first k terms in the convolution counting marked visits. -/
def visits (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visits n k + C k * C (n-k)

theorem telescope (n k : Nat) (hk : k ≤ n+1) :
    (n+1)*visits (n+1) k + k*C k*C (n+1-k) =
    4*(n+1)*visits n k := by
  induction k with
  | zero => simp [visits]
  | succ k ih =>
    have h := ih (by omega)
    rw [visits,visits,show n+1-(k+1) = n-k by omega]
    have a : (n+1)*(C k*C (n+1-k)) + (k+1)*C (k+1)*C (n-k) =
        k*C k*C (n+1-k) + 4*(n+1)*(C k*C (n-k)) := by
      have j : n+1-k = n-k+1 := by omega
      rw [j,ratio,show n+1 = k+(n-k+1) by omega]
      generalize n-k = t
      have r := ratio t
      rw [Nat.add_mul, Nat.mul_left_comm (t+1), r]
      grind
    rw [Nat.mul_add, Nat.mul_add (4*(n+1))]
    omega

theorem convolution (n : Nat) : visits n (n+1) = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := telescope n (n+1) (by omega)
    rw [ih, Nat.sub_self] at h
    have c : C 0 = 1 := rfl
    rw [visits, Nat.sub_self, c, Nat.pow_succ]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [c] at h
    grind

end LinearMatroid.BatchBridge
