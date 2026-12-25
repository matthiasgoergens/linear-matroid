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

namespace LinearMatroid.DecisionPrice
/-- Global completion followed by one square repair. Here u bounds
sqrt(2kn), and e bounds entropy of the residual error mask in bits. -/
theorem noisy (R W residual fixed cost overhead k e u volume : Rat)
    (pos : 0 ≤ R) (sim : R*W ≤ cost + overhead + R*residual + 9*R*volume)
    (save : residual + fixed ≤ W + 9*k + 3*e)
    (small : volume ≤ 4*u) :
    R*fixed ≤ cost + overhead + R*(9*k + 3*e + 36*u) := by
  have := Rat.mul_le_mul_of_nonneg_left save pos
  have := Rat.mul_le_mul_of_nonneg_left small pos
  grind

/-- Sum the masses of all selected disjoint subproblems before
charging the price of their local decisions just once. -/
theorem packing (R g s w h cost allowance scale : Rat)
    (pos : 0 ≤ R) (nn : 0 ≤ scale)
    (low : g ≤ 2*scale*(35*s + (w-35*h)))
    (bill : R*(w-35*h) ≤ 2*(cost+R*allowance)) :
    R*g ≤ 2*scale*(35*R*s + 2*(cost+R*allowance)) := by
  have := Rat.mul_le_mul_of_nonneg_left low pos
  have := Rat.mul_le_mul_of_nonneg_left bill nn
  grind

/-- Membership errors propagate down a disjoint frontier by addition,
even if one bit changes repeatedly on the path. -/
theorem propagate {α : Type} (G P Q : α → Prop) (xs : List α) :
    sizeOfMask (fun i => ¬(G i ↔ Q i)) xs ≤
    sizeOfMask (fun i => ¬(G i ↔ P i)) xs + sizeOfMask (fun i => ¬(P i ↔ Q i)) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [sizeOfMask,tally] at *
    by_cases a : G x <;> by_cases b : P x <;> by_cases c : Q x <;> simp [a,b,c] <;> omega

end LinearMatroid.DecisionPrice

namespace LinearMatroid.DecisionPrice
theorem overlap (w h kept unique : Rat)
    (filter : w+h ≤ kept+18*h) (retain : 3*kept ≤ 4*unique) :
    w-53*h ≤ 4*(unique-(w+h)/2) := by grind

theorem overlapRounds (h w : Nat → Nat) (d z : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 53*h j + z) :
    w d ≤ 54^d * (53*h 0 + z) := by
  have bound (i : Nat) (le : i ≤ d) : 53*h i + z ≤ 54^i * (53*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (54^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

end LinearMatroid.DecisionPrice

namespace LinearMatroid.DecisionPrice

/-- If the probability of no report times one plus the current load
is at most one, another independent trial preserves this invariant. -/
theorem missStep (q s p : Rat) (hq : 0 ≤ q) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (inv : q*(1+s) ≤ 1) :
    q*(1-p)*(1+(s+p)) ≤ 1 := by
  have := Rat.mul_nonneg (Rat.mul_nonneg hq hp) (show 0 ≤ s+p by grind)
  grind

/-- Scale the load by one third. Each unit of capped load earns at
least a quarter of a distinct report. -/
theorem cappedLoad (q s y : Rat) (hs : 0 ≤ s)
    (cap : y ≤ 1) (load : y ≤ 3*s) (inv : q*(1+s) ≤ 1) :
    y ≤ 4*(1-q) := by
  by_cases h : q ≤ 3/4
  · grind
  have := Rat.mul_le_mul_of_nonneg_right (show 3/4 ≤ q by grind) hs
  grind

end LinearMatroid.DecisionPrice
