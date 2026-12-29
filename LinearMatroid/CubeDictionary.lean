import Std

/-! Code lengths and likelihood penalties in a hidden tree of subcubes.
Refine a split on several bits into binary splits with zero bills at
the artificial nodes. Each real node has positive dimension. -/
namespace LinearMatroid.CubeDictionary

inductive Bill : Nat → Nat → Prop where
  | stop (d w : Nat) (cap : w ≤ 16*d*d) : Bill d w
  | fork {d x y w : Nat} (l : Bill d x) (r : Bill d y)
      (cap : w ≤ 16*(d+1)*(d+1)) : Bill (d+1) (x+y+w)

def reserve (d : Nat) := 16*(d*d + 4*d + 6)

theorem balance (d : Nat) :
    reserve (d+1) + 16*(d+1)*(d+1) = 2*reserve d := by
  unfold reserve
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  omega

theorem leaf (d : Nat) : reserve d + 16*d*d ≤ 96*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [balance, Nat.pow_succ]
    omega

theorem linear {d w : Nat} (h : Bill d w) : w + reserve d ≤ 96*2^d := by
  induction h with
  | stop d w cap => have := leaf d; omega
  | @fork d x y w l r cap ih jh =>
    have := balance d
    rw [Nat.pow_succ]
    omega

/-- Tag, split length, coordinate list, three counts and two
count fields for the likelihood loss. -/
theorem fields (d : Nat) (pos : 1 ≤ d) :
    1 + (d+1) + d*d + 3*(d+1) + 2*(d+1) ≤ 16*d*d := by
  have := Nat.mul_le_mul_left d pos
  rw [Nat.mul_one] at this
  rw [Nat.mul_assoc]
  omega

end LinearMatroid.CubeDictionary

namespace LinearMatroid.CubeDictionary

/-- Run the model solver for twice the easy-set threshold and then
fall back to a minimax solver. All quantities are scaled so that
the minimax cost is one. -/
theorem escape (mass b finished cost : Rat)
    (speed : mass ≤ 2*finished)
    (fallback : cost ≤ 2*b + (1-finished))
    (hard : 1 ≤ cost) : mass ≤ 4*b := by
  grind

end LinearMatroid.CubeDictionary
