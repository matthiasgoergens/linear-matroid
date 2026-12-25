import LinearMatroid.SquareRepair

/-! Repair with an arbitrary terminal solver. At each height the counts
can be aggregate expected counts scaled to a common integer denominator. -/
namespace LinearMatroid.RepairFrontier

def scale : Nat → Nat
  | 0 => 2
  | h+1 => scale h * scale h

theorem scale_eq (h : Nat) : scale h = 2^(2^h) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [scale, ih, Nat.pow_succ 2 h, Nat.mul_two, Nat.pow_add]

def fee : Nat → Nat
  | 0 => 0
  | h+1 => 2 * fee h + 24

theorem fee_eq (h : Nat) : fee h + 24 = 24 * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [fee, Nat.pow_succ]; omega

/-- N labels, k errors, q cost units. L/2 units per terminal label.
A step charges one unit per parent label and aggregates all four
child calls, using their combined error instead of four independent
upper bounds. -/
inductive Bill (L : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {N k q} (cost : 2*q ≤ L*N) : Bill L 0 N k q
  | step {h N k q m u t} (small : scale h ≤ L)
      (size : 2*scale h*m ≤ N + 16*scale h*scale h*k)
      (errors : u ≤ 2*k) (cost : q ≤ N+t)
      (child : Bill L h m u t) : Bill L (h+1) N k q

theorem estimate {L h N k q : Nat} (b : Bill L h N k q) :
    scale h*q ≤ (2*scale h+L)*N + scale h*fee h*L*k := by
  induction b with
  | stop cost =>
    simp only [scale,fee,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.add_mul]
    omega
  | @step h N k q m u t small size errors cost _ ih =>
    rw [scale, fee, ← Nat.mul_assoc 2]
    apply SquareRepair.charge (scale h) L N m k q (fee h)
      (by rw [scale_eq]; exact Nat.two_pow_pos _) small size
    have sum := Nat.mul_le_mul_left (scale h) cost
    have err := Nat.mul_le_mul_left (scale h*fee h*L) errors
    rw [Nat.mul_add] at sum
    rw [show scale h*fee h*L*(2*k) = scale h*2*fee h*L*k by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]] at err
    omega

theorem finish {L h N k q : Nat} (b : Bill L h N k q) (large : L ≤ scale h) :
    q ≤ 3*N + 24*2^h*L*k := by
  have pos : 0 < scale h := by rw [scale_eq]; exact Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (estimate b)
  rw [Nat.mul_add, ← Nat.mul_assoc _ 3 N, ← Nat.mul_assoc _ _ k,
    ← Nat.mul_assoc _ _ L]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by have := fee_eq h; omega)))

end LinearMatroid.RepairFrontier
