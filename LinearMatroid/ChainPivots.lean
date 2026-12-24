import Std

/-! Deterministic pivot chains.  The layer base B is at least two.
All costs are actual nonnegative integer counts, avoiding logarithms
and rational arithmetic by clearing powers of two. -/
namespace LinearMatroid.ChainPivots

/-- Each packet hits at least half its size in distinct chains.
Combine incidence lower and upper bounds to get the greedy step. -/
theorem hit {scale chains budget u best incidence : Nat}
    (pos : 0 < scale) (width : chains ≤ scale * budget)
    (lo : scale * u ≤ 2 * incidence) (hi : incidence ≤ chains * best) :
    u ≤ 2 * budget * best := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have e := Nat.mul_le_mul_right best width
  rw [Nat.mul_assoc] at e
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  omega

/-- h is the total weight hit and leftover is the final unhit weight.
Each step is credited only with the packets it hits for the first time. -/
theorem accumulate (budget leftover : Nat) (steps : List Nat)
    (gain : ∀ s ∈ steps, leftover ≤ 2 * budget * s) :
    steps.length * leftover ≤ 2 * budget * steps.sum := by
  induction steps with
  | nil => simp
  | cons x xs ih =>
    have e := gain x (by simp)
    have z := ih (fun s h => gain s (by simp [h]))
    rw [List.length_cons, Nat.succ_mul, List.sum_cons, Nat.mul_add]
    omega

theorem progress {budget m retired : Nat} (steps : List Nat)
    (pos : 0 < budget) (full : steps.length = budget ∨ m ≤ steps.sum)
    (gain : ∀ s ∈ steps, m - steps.sum ≤ 2 * budget * s)
    (middle : steps.sum ≤ 4 * retired) : m ≤ 12 * retired := by
  have a := accumulate _ _ _ gain
  cases full with
  | inr => omega
  | inl h =>
    rw [h,Nat.mul_comm 2 budget,Nat.mul_assoc budget] at a
    have := Nat.le_of_mul_le_mul_left a pos
    omega

/-- Sparse pivot samples across a layer j+d. Here w = B^j,
g = B^(d+2), stride = g * 2^d. Also applies to nearby lower
layers with g = B^2 and d = 0. -/
theorem thinPivots {w g d m t chains samples : Nat}
    (pos : 0 < g) (pivots : w*t ≤ m) (width : chains ≤ w*g)
    (stride : samples*(g*2^d) ≤ chains*t) : samples*2^d ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have a := Nat.mul_le_mul_right t width
  have h := Nat.mul_le_mul_left g pivots
  rw [Nat.mul_comm w g,Nat.mul_assoc] at a
  rw [Nat.mul_left_comm] at stride
  omega

/-- Thinning the layer chains instead, d levels below j. -/
theorem thinChains {d m samples size : Nat}
    (scale : size ≤ 2^d*m) (stride : samples*(2^d*2^d) ≤ size) :
    samples*2^d ≤ m := by
  rw [Nat.mul_left_comm] at stride
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans stride scale) (Nat.pow_pos (by decide))

theorem copies {B i d m t chains : Nat}
    (base : 2 ≤ B) (width : chains ≤ B^(i+2))
    (pivots : B^(i+2+d)*t ≤ m) :
    chains*t*2^(d+2) ≤ 4*m := by
  rw [Nat.pow_add B (i+2),Nat.mul_right_comm] at pivots
  have p := Nat.mul_le_mul (Nat.mul_le_mul_right t width) (Nat.pow_le_pow_left base d)
  rw [Nat.pow_add,← Nat.mul_assoc]
  omega

/-- Tail of the charge with a geometrically decreasing budget.
d is the distance of the first layer from the chosen one. -/
theorem sumLayers (a d : Nat) (cost : List Nat)
    (cap : ∀ i c, cost[i]? = some c → c * 2^(d+i) ≤ (d+i+1)*a) :
    cost.sum * 2^d ≤ (2*d+4)*a := by
  induction cost generalizing d with
  | nil => simp
  | cons c cs ih =>
    have now := cap 0 c (by simp)
    simp only [Nat.add_zero] at now
    have tail := ih (d+1) (by
      intro i x hi
      have h := cap (i+1) x (by simpa using hi)
      rw [show d + (i+1) = d+1+i by omega] at h
      exact h)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 2 (d+1) a, Nat.add_mul] at tail
    rw [List.sum_cons, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.add_mul] at now
    omega

/-- Unify the far layers on either side. For upper layers 'units'
is the number of layer labels, for lower layers it counts copies
of the pivot list. -/
theorem layer {cost samples units d m b : Nat}
    (base : 1 ≤ b) (thin : samples*2^d ≤ m)
    (side : (units*2^d ≤ m ∧ cost ≤ samples + (1+b*(d+2)+d)*units) ∨
            (units*2^d ≤ 4*m ∧ cost ≤ samples + (1+2*d)*units)) :
    cost * 2^d ≤ (d+1)*(9*b*m) := by
  have p : m ≤ b*m := by simpa using Nat.mul_le_mul_right m base
  have q : d*m ≤ d*(b*m) := Nat.mul_le_mul_left d p
  rw [Nat.add_mul, Nat.mul_assoc 9, Nat.mul_left_comm d 9]
  rcases side with ⟨u,c⟩|⟨u,c⟩
  · have h := Nat.mul_le_mul_right (2^d) c
    rw [Nat.add_mul, Nat.mul_assoc _ units] at h
    have t := Nat.mul_le_mul_left (1+b*(d+2)+d) u
    conv at t => rhs; rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm b (d+2),Nat.mul_assoc (d+2),Nat.add_mul]
    omega
  · have h := Nat.mul_le_mul_right (2^d) c
    rw [Nat.add_mul, Nat.mul_assoc _ units] at h
    have t := Nat.mul_le_mul_left (1+2*d) u
    conv at t => rhs; rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_left_comm d 4]
    omega

def Charged (a : Nat) (cost : List Nat) :=
  ∀ i c, cost[i]? = some c → c * 2^i ≤ (i+1)*a

/-- Record the distant lower layers starting with three zero entries.
Each of the two nearby lower layers costs at most 13*b*m. -/
theorem roundCost {b m retired cost : Nat} (lower upper : List Nat)
    (lo : Charged (9*b*m) lower) (hi : Charged (9*b*m) upper)
    (progressBound : m ≤ 12 * retired)
    (work : cost ≤ lower.sum + upper.sum + 26*b*m + 2*b*m + 70*b*m) :
    cost ≤ 2040*b*retired := by
  have x := sumLayers (9*b*m) 0 lower (by simpa [Charged] using lo)
  have y := sumLayers (9*b*m) 0 upper (by simpa [Charged] using hi)
  have z := Nat.mul_le_mul_left b progressBound
  rw [Nat.mul_left_comm b 12] at z
  rw [Nat.mul_assoc 9] at x y
  simp only [Nat.pow_zero,Nat.mul_one] at x y
  rw [Nat.mul_assoc 26,Nat.mul_assoc 2,Nat.mul_assoc 70] at work
  rw [Nat.mul_assoc]
  omega
end LinearMatroid.ChainPivots
