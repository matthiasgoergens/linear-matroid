import LinearMatroid.FreeRows

/-! Unequal release probabilities. Counts can be expectations cleared
by a common denominator. j² is the inverse row rate, c+1 the inverse
outsider rate, h the inverse guaranteed survival fraction. -/
namespace LinearMatroid.UnequalRelease

theorem many (q r g l k u j c h : Nat)
    (survive : q ≤ h*r) (budget : j^2*k ≤ q)
    (hits : u = c*k) (charge : l ≤ j^2*u)
    (heavy : (2*h*c+1)*r ≤ (2*h*c+1)*g + l) :
    q ≤ 2*h*g := by
  have le : l ≤ c*q := by
    apply Nat.le_trans charge
    rw [hits,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left c budget
  have a := Nat.mul_le_mul_left (2*h*c+1) survive
  have b := Nat.mul_le_mul_left h heavy
  have d := Nat.mul_le_mul_left h le
  have e : (h*c+1)*q ≤ (h*c+1)*(2*h*g) := by grind
  exact Nat.le_of_mul_le_mul_left e (by omega)

/-- A is the growth factor of the suspended nomination rounds.
Only an upper bound on the cumulative charge for the best round is needed. -/
theorem score (q h g u A w e : Nat)
    (manyRows : q ≤ 2*h*g) (small : 4*h*A*u ≤ q)
    (rounds : 96*g + (A-1)*96*e ≤ 96*A*u + (A-1)*w) :
    q + 4*h*(A-1)*96*e ≤ 4*h*(A-1)*w := by
  have a := Nat.mul_le_mul_left (4*h) rounds
  grind

/-- One filtering step before recursion. The sample has expected size m,
rank at most q/j² and passes v labels. -/
theorem volume (q m j t v : Nat)
    (size : m ≤ 2*q) (sample : j*t ≤ m) (keep : j*v ≤ q) :
    j*(t+v) ≤ 3*q := by rw [Nat.mul_add]; omega
end LinearMatroid.UnequalRelease
