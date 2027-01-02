import Std

/-! One nonadaptive batch for binary packet trees with deletions. -/
namespace LinearMatroid.WindowBatch

inductive Tree where
  | leaf
  | fork (a b : Tree)

def size : Tree → Nat
  | .leaf => 1
  | .fork a b => size a + size b

theorem positive (t : Tree) : 0 < size t := by
  induction t <;> simp [size] <;> omega

def probes : Tree → Nat
  | .leaf => 0
  | .fork a b => probes a + probes b + 2 * (min (size a) (size b)).log2 + 1

theorem lg {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases z : a = 0
  · simp [z]
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b.log2+1 ≤ a.log2 by omega)
  have := Nat.log2_self_le z
  have := Nat.lt_log2_self (n := b)
  omega

theorem cost (t : Tree) : probes t + 3 + 2*(size t).log2 ≤ 3*size t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    have pa := positive a
    have pb := positive b
    simp only [size,probes]
    rcases Nat.le_total (size a) (size b) with h | h
    · have := lg (show size a + size b ≤ 2*size b by omega)
      rw [Nat.log2_two_mul (by omega)] at this
      rw [Nat.min_eq_left h]
      omega
    · have := lg (show size a + size b ≤ 2*size a by omega)
      rw [Nat.log2_two_mul (by omega)] at this
      rw [Nat.min_eq_right h]
      omega

def fixed (j : Nat) : Tree → Nat
  | .leaf => 0
  | .fork a b => fixed j a + fixed j b + min (min (size a) (size b)) (2^j)

def credit (j n : Nat) := n * (1 + min n.log2 j)

theorem join (j a b : Nat) (ha : 0 < a) (ab : a ≤ b) :
    credit j a + credit j b + min a (2^j) + min (a+b) (2^j) ≤
      credit j (a+b) + min a (2^j) + min b (2^j) := by
  have hb := lg (show b ≤ a+b by omega)
  have up := lg (show 2*a ≤ a+b by omega)
  rw [Nat.log2_two_mul (by omega)] at up
  unfold credit
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_left b (show 1+min b.log2 j ≤ 1+min (a+b).log2 j by omega)
  by_cases small : a.log2 < j
  · have w := Nat.mul_le_mul_left a
      (show 1+min a.log2 j+1 ≤ 1+min (a+b).log2 j by omega)
    rw [Nat.mul_add,Nat.mul_one] at w
    omega
  have := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show j ≤ a.log2 by omega)) (Nat.log2_self_le (Nat.ne_of_gt ha))
  rw [Nat.min_eq_right (show j ≤ a.log2 by omega),
    Nat.min_eq_right (show j ≤ (a+b).log2 by omega)] at *
  omega

theorem fixedCost (j : Nat) (t : Tree) :
    fixed j t + min (size t) (2^j) ≤ credit j (size t) := by
  induction t with
  | leaf => simp [fixed,size,credit]; omega
  | fork a b ha hb =>
    simp only [fixed,size]
    rcases Nat.le_total (size a) (size b) with h | h
    · have := join j _ _ (positive a) h
      rw [Nat.min_eq_left h]
      omega
    · have w := join j _ _ (positive b) h
      rw [Nat.add_comm (size b) (size a)] at w
      rw [Nat.min_eq_right h]
      omega

/-- At the sparse windows, union over choices of at least j+1
contaminated samples. Probability numerators use common denominator s. -/
theorem sparse (j d s : Nat) (h : 8*d ≤ s) :
    2^j * (2^(2*j+1) * d^(j+1)) ≤ 2*d*s^j := by
  have le := Nat.pow_le_pow_left h j
  rw [Nat.mul_pow,show 8 = 2^3 by decide, ← Nat.pow_mul] at le
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2*d) le)
  rw [← Nat.mul_assoc,← Nat.pow_add,show j+(2*j+1) = 3*j+1 by omega,
    Nat.pow_succ,Nat.pow_succ d]
  exact Nat.le_of_eq (by ac_rfl)

/-- At a common dyadic scale the split positions are separated by r.
A label cannot lie in five of the windows. -/
theorem overlap (r x a b c d e : Nat)
    (ab : a+r ≤ b) (bc : b+r ≤ c) (cd : c+r ≤ d) (de : d+r ≤ e)
    (right : x < a+2*r) (left : e ≤ x+2*r) : False := by omega

/-- A longest remaining dense interval absorbs every shorter interval
meeting it after expanding its length threefold. -/
theorem absorb (a b s t : Nat) (len : t ≤ s)
    (touch₁ : a < b+t) (touch₂ : b < a+s) :
    a ≤ b+s ∧ b+t ≤ a+2*s := by omega

theorem dense (s d : Nat) (h : s ≤ 8*d) : 3*(2*s) ≤ 48*d := by omega

/-- Two rival orders made indistinguishable by moving k labels each. -/
theorem hide (d k gap e f : Nat) (budget : k ≤ d) (large : 140*d ≤ gap)
    (pos : 0 < d) (triangle : gap ≤ k+e+f+k) : 65*d < e ∨ 65*d < f := by omega

end LinearMatroid.WindowBatch
