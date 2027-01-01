import Std

/-! All-or-nothing answers on collections of matroid rows. -/
namespace LinearMatroid.BinaryRows

/-- With the earlier prefix fixed, a decisive adjacent transposition
forces both singleton gains to be one and the pair gain to be one. -/
theorem pivot (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ua : a ≤ 1) (ub : b ≤ 1) (ca : a ≤ c) (cb : b ≤ c)
    (different : c < a+b) : a = 1 ∧ b = 1 ∧ c = 1 := by omega

/-- On the q+1 vertices through a single exchange, t is the common cap.
Attaching q+1 petals of rank 2t with a matching of rank (q+1)t
in the union bounds the excess rank x by t/q. -/
theorem petals (q x t : Int)
    (upper : (q+1)*t ≤ (q+1)*(2*t) - q*(t+x)) : q*x ≤ t := by
  grind

/-- A sliding path between disjoint keys uses q such gains.
If the quotient is not integral they cannot sum to t. -/
theorem denominator (q t : Nat)
    (path : t ≤ q*(t/q)) : q ∣ t := by
  exact ⟨t/q, Nat.le_antisymm path (Nat.mul_div_le t q)⟩

/-- Changes on fresh keys are charged to incorrect forced decisions. -/
theorem row (wrong spill disagree prior : Nat)
    (shift : spill ≤ prior) (triangle : wrong ≤ disagree+spill) :
    wrong ≤ disagree+prior := by omega

/-- One random row. The extra term is a constant shift in the
recurrence, absorbing intrinsic disagreement. -/
theorem recurrence (old new p k : Rat) (h : new ≤ old+p*(old+k)) :
    new+k ≤ (1+p)*(old+k) := by grind

end LinearMatroid.BinaryRows
