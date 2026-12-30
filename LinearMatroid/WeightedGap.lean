import LinearMatroid.UniformRelease

/-! Heterogeneous interior reservations. All ranks below are zero based. -/
namespace LinearMatroid.WeightedGap
open UniformRelease

theorem vote (q p mass rank : Nat) (lo : 0 < p) (hi : p < q) :
    (fill q (mass+p) rank > p ↔ q*rank < mass) ∧
    (fill q (mass+p) rank = p ↔ q*rank = mass) ∧
    (fill q (mass+p) rank < p ↔ mass < q*rank) := by
  unfold fill
  omega

/-- Every marked item reinserted in a neutral gap must land in
the same short window determined by the augmented sample alone. -/
theorem window (q mass added j h i : Nat) (pos : 0 < q)
    (neutral : q*j = mass) (cap : added ≤ q*h)
    (first : j ≤ i) (last : i < j+h) :
    (mass+added)/q - h ≤ i ∧ i < (mass+added)/q + h := by
  have lower : j ≤ (mass+added)/q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]; omega
  have upper : (mass+added)/q < j+h+1 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Seen mass is below capacity and unseen mass is positive. -/
theorem split (q a s seen fresh : Nat) (under : seen < q*s)
    (left : 0 < fresh) :
    q*(a-s) + 1 ≤ fresh + (q*a - (seen+fresh)) := by
  rw [Nat.mul_sub]
  omega

theorem strict (q s seen fresh : Nat) (under : seen < q*s)
    (left : 0 < fresh) : seen < min (q*s) (seen+fresh) := by omega

end LinearMatroid.WeightedGap
