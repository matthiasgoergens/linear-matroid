import LinearMatroid.HardSplits
import LinearMatroid.Nomination

/-! At a record, certified labels pay for a sampled nomination core. -/
namespace LinearMatroid.DecisionPrice
open HardSplits

/-- Perspective of the hard-prior potential at the original density.
The extra term lost with each removed label is nonnegative. -/
theorem tangentMass (n m x y : Rat) (hm : 0 ≤ m) (sub : m ≤ n) :
    m*g y ≤ n*g x + (3-2*x)*(m*y-n*x) := by
  have sq (a : Rat) : 0 ≤ a*a := by
    by_cases h : 0 ≤ a
    · exact Rat.mul_nonneg h h
    · have t : 0 ≤ -a := by grind
      have := Rat.mul_nonneg t t
      grind
  have := Rat.mul_nonneg hm (sq (y-x))
  have := Rat.mul_nonneg (show 0 ≤ n-m by grind) (sq x)
  unfold g
  grind

theorem price (R W residual fixed cost : Rat) (nonneg : 0 ≤ R)
    (simulate : R*W ≤ cost + R*residual)
    (save : residual + fixed ≤ W) :
    R*fixed ≤ cost := by
  have := Rat.mul_le_mul_of_nonneg_left save nonneg
  grind

/-- Sampling the dual core with probability 1/18 at ceiling price
9R per label, then restoring all certified winners. -/
theorem sample (R w h fixed cost : Rat) (nonneg : 0 ≤ R) (pos : 0 ≤ h)
    (kept : w+h ≤ fixed+18*h)
    (bill : R*fixed ≤ cost + R*(w+h)/2) :
    R*(w-35*h) ≤ 2*cost := by
  have := Rat.mul_le_mul_of_nonneg_left kept nonneg
  have := Rat.mul_nonneg nonneg pos
  grind

theorem rounds (h w : Nat → Nat) (d z : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 35*h j + z) :
    w d ≤ 36^d * (35*h 0 + z) := by
  have bound (i : Nat) (le : i ≤ d) : 35*h i + z ≤ 36^i * (35*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (36^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

end LinearMatroid.DecisionPrice
