import LinearMatroid.JointRepair
import LinearMatroid.RowSketch

/-! The support of the actual answers and the work of joint correction. -/
namespace LinearMatroid.UnionCharge

/-- For a label winning in m rows, missing all those rows costs m
false negatives. Probability of selecting a row is p. -/
theorem unseen (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (m : Nat) :
    p*m*(1-p)^m ≤ 1 - (1-p)^m := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-p by grind)
    have b : 0 ≤ (1-p)^m := by
      clear a ih
      induction m with
      | zero => simp; grind
      | succ m h => rw [Rat.pow_succ]; exact Rat.mul_nonneg h (by grind)
    have c := Rat.mul_nonneg (RowSketch.sq p) b
    have d := Rat.mul_nonneg (Rat.mul_nonneg lo (show (0:Rat) ≤ m by grind)) b
    have e := Rat.mul_nonneg lo (show 0 ≤ 1-(1-p)^m by grind)
    rw [Rat.pow_succ]
    push_cast
    grind

/-- Count distinct keys once per stage, but proposed winners once per
row. The survivors can be charged twice, in the two currencies. -/
theorem mass (s mid last a m l v u w z : Nat)
    (middle : mid ≤ s+v+u) (final : last ≤ w+z)
    (proposalsMid : m ≤ a+v) (proposalsEnd : l ≤ w) :
    (s+a) + (mid+m) + (last+l) ≤ 2*(s+a) + 2*(v+u+w+z) := by omega

/-- Terminal rank never exceeds predictions plus errors. -/
theorem terminal (keys wins pred missing k : Nat) (size : wins ≤ pred + missing)
    (err : missing ≤ k) : keys + wins ≤ keys + pred + k := by omega

/-- If each step is bounded in the combined units comparisons + L
times ordinary input volume, extract the two separate guarantees.
The error input to JointRepair.Bill is twice the actual error. -/
theorem separate {L h N k c v : Nat}
    (b : JointRepair.Bill L h N (2*k) (c + L*v))
    (large : L ≤ RepairFrontier.scale h) :
    c ≤ 3*N + 66*2^h*L*k ∧ L*v ≤ 3*N + 66*2^h*L*k := by
  have f := JointRepair.finish b large
  rw [show 33*2^h*L*(2*k) = 66*2^h*L*k by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc, ← Nat.mul_assoc]] at f
  omega

end LinearMatroid.UnionCharge
