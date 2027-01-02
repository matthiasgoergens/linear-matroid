import LinearMatroid.ActivePivots
import LinearMatroid.PivotBlocks

namespace LinearMatroid.ActiveBlocks

/-- Both orientations together use at most 4r key vertices. -/
theorem keys (old discovered missed r : Nat) (o : old ≤ 2*r)
    (new : discovered ≤ missed) (outside : missed ≤ 2*r) :
    old + discovered ≤ 4*r := by omega

/-- One live round, including the cost of waking labels for the next.
'bad' counts witnesses in failed blocks or in the sparse tail. -/
theorem liveBill (a next p s bad retired b r live future : Nat)
    (pos : 1 ≤ b) (size : 2*p+s ≤ a+2*r) (few : s ≤ 2*r)
    (paid : p ≤ b*retired + bad) (drop : next+retired ≤ 2*p+s)
    (mono : next+retired ≤ a+2*r) (start : a ≤ live)
    (wake : future ≤ next+6*r) :
    live + 2*b*future ≤ 2*b*live + (16*b+2)*r + 2*bad := by
  have h := PivotBlocks.roundBill a (2*r) next p s bad retired b pos size few paid drop mono
  have w := Nat.mul_le_mul_left (2*b) wake
  have z := Nat.mul_le_mul_right (live-a) (show 1 ≤ 2*b by omega)
  rw [Nat.one_mul,Nat.mul_sub] at z
  have := Nat.mul_le_mul_left (2*b) start
  rw [Nat.mul_add,Nat.mul_assoc 2 b (6*r),Nat.mul_left_comm b 6] at w
  rw [Nat.mul_add,Nat.mul_assoc 2 b (2*r),Nat.mul_left_comm b 2] at h
  rw [Nat.add_mul,Nat.mul_assoc 16 b]
  omega

/-- Using b=3 and grouping by equal pairs gives at most two
leftovers on each of at most (4r)^2 keys. -/
theorem triple (r pairs bad : Nat) (bound : pairs ≤ (4*r)*(4*r))
    (left : bad ≤ 2*pairs) : bad ≤ 32*(r*r) := by
  rw [Nat.mul_assoc 4 r, Nat.mul_left_comm r 4] at bound
  omega
end LinearMatroid.ActiveBlocks
