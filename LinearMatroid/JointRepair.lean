import LinearMatroid.RepairFrontier
import LinearMatroid.JointForest

namespace LinearMatroid.JointRepair
open RepairFrontier

/-- The sampled key counts once at corner zero and once across
the two middle corners, even with different roles in different rows. -/
theorem key (s mid last v u w z : Nat)
    (middle : mid ≤ s + v + u) (final : last ≤ w + z) :
    s + mid + last ≤ 2*s + v + u + w + z := by omega

/-- Common integer units for the expected counts. The filter cost
has a survivor term and the joint leaf has an error term. -/
inductive Bill (L : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {N k q} (cost : 2*q ≤ L*N + 2*L*k) : Bill L 0 N k q
  | step {h N k q m u t} (small : scale h ≤ L)
      (size : 2*scale h*m ≤ N + 16*scale h*scale h*k)
      (errors : u ≤ 2*k) (cost : q ≤ N+8*scale h*k+t)
      (child : Bill L h m u t) : Bill L (h+1) N k q

def extra : Nat → Nat
  | 0 => 1
  | h+1 => 2 * extra h + 8

theorem extra_eq (h : Nat) : extra h + 8 = 9 * 2^h := by
  induction h with
  | zero => simp [extra]
  | succ h ih => rw [extra, Nat.pow_succ]; omega

/-- Subtract the extra fees and reuse the single-instance recurrence. -/
theorem reduce {L h N k q : Nat} (b : Bill L h N k q) :
    RepairFrontier.Bill L h N k (q - extra h * L * k) := by
  induction b with
  | stop cost =>
    apply RepairFrontier.Bill.stop
    simp only [extra,Nat.one_mul]
    rw [Nat.mul_assoc] at cost
    omega
  | @step h N k q m u t small size errors cost _ ih =>
    refine RepairFrontier.Bill.step small size errors ?_ ih
    have a := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 8 small)
    have c := Nat.mul_le_mul_left (extra h*L) errors
    rw [extra, Nat.add_mul, Nat.add_mul]
    rw [show extra h*L*(2*k) = 2*extra h*L*k by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]] at c
    omega

theorem finish {L h N k q : Nat} (b : Bill L h N k q) (large : L ≤ scale h) :
    q ≤ 3*N + 33*2^h*L*k := by
  have t := RepairFrontier.finish (reduce b) large
  have e := Nat.mul_le_mul_right k (Nat.mul_le_mul_right L
    (show extra h ≤ 9 * 2^h by have := extra_eq h; omega))
  rw [show 33*2^h*L*k = 24*2^h*L*k + 9*2^h*L*k by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]]
  omega

end LinearMatroid.JointRepair
