import Std

/-! Refresh rounding in every live minor. All expectations can be
multiplied by a common positive denominator. -/
namespace LinearMatroid.RefreshScreen

/-- With 128 r² chunks, a sample rate 1/(4r) contracts the live
volume by r up to an absolute error from the original pointers. -/
theorem shrink (r N e bad next : Nat)
    (rounding : 128*r*r*e ≤ 4*N + 128*r*r*(4*bad))
    (corners : 2*r*next ≤ N + 16*r*r*e) :
    r*next ≤ N + r*(32*r*bad) := by
  have h := Nat.mul_le_mul_left 8 corners
  grind

/-- Z and W already include the number of potential nodes at this
level. A is the local comparison rate and L the terminal rate. -/
inductive Bill (r A L : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | stop {N Z W cost} (fee : cost ≤ L*N) : Bill r A L 0 N Z W cost
  | step {h N Z W cost M rest} (volume : r*M ≤ N + r*Z)
      (fee : cost ≤ A*N + W + rest)
      (child : Bill r A L h M (4*Z) (4*W) rest) :
      Bill r A L (h+1) N Z W cost

theorem total {r A L h N Z W cost : Nat} (b : Bill r A L h N Z W cost)
    (pos : 2 ≤ r) :
    r^h * cost ≤ (2*A*r^h + L)*N + r^h * 8^h * ((2*A+L)*Z + W) := by
  induction b with
  | stop fee =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.add_mul]
    omega
  | @step h N Z W cost M rest volume fee _ ih =>
    have a := Nat.mul_le_mul_left (r^(h+1)) fee
    have c := Nat.mul_le_mul_left r ih
    have d := Nat.mul_le_mul_left (2*A*r^h + L) volume
    have u := Nat.mul_le_mul_right (A*r^h*N) pos
    have v := Nat.mul_le_mul_left (r*L*Z) (show 1 ≤ r^h from
      Nat.pow_pos (by omega))
    have w := Nat.mul_le_mul_left (r^(h+1)*W) (show 1 ≤ 8^h from Nat.pow_pos (by decide))
    have y := Nat.mul_le_mul_left (r^(h+1)*A*Z) (show 1 ≤ 8^h from Nat.pow_pos (by decide))
    have z := Nat.mul_le_mul_left (r^(h+1)*L*Z) (show 1 ≤ 8^h from Nat.pow_pos (by decide))
    simp only [Nat.pow_succ r h,Nat.pow_succ 8 h] at *
    grind

end LinearMatroid.RefreshScreen
