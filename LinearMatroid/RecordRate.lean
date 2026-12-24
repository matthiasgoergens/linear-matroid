import LinearMatroid.Posterior
import LinearMatroid.Repair

/-! Charging exact subproblems at the worst learning rate up to a fixed
size ceiling. All quantities below are expectations, with the common
scale absorbed into the units. -/
namespace LinearMatroid.RecordRate

/-- The prediction step costs at most 2n/a. The recursive size
bound 31n/32 then pays for exact solves at rate K/a. -/
theorem bootstrap (a n predict filters children cost K : Rat)
    (pred : a*predict ≤ 2*n)
    (localCost : 32*a*filters + 64*n ≤ K*n)
    (kpos : 0 ≤ K) (shrink : 32*children ≤ 31*n)
    (total : a*cost ≤ a*(predict+filters) + K*children) :
    a*cost ≤ K*n := by
  have := Rat.mul_le_mul_of_nonneg_left shrink kpos
  grind

/-- A record prior bounds the progress made by a hybrid experiment
with ordinary comparisons and exact optimisation calls. -/
theorem transfer (a K ordinary volume calls gain : Rat)
    (hard : gain ≤ 2*a*(ordinary+calls)) (solve : a*calls ≤ K*volume) :
    gain ≤ 2*a*ordinary + 2*K*volume := by grind

/-- Cap the full simulation by twice its expected budget on each
covered input. Half the covered mass survives the cap. -/
theorem cap (a n mass success gain cost budget : Rat)
    (apos : 0 ≤ a) (npos : 0 ≤ n)
    (markov : mass ≤ 2*success) (leaf : success*n ≤ 192^2*gain)
    (rate : gain ≤ 2*a*cost) (trunc : cost ≤ 2*budget) :
    mass*n ≤ 8*192^2*a*budget := by
  have := Rat.mul_le_mul_of_nonneg_left trunc apos
  have := Rat.mul_le_mul_of_nonneg_right markov npos
  grind

/-- A two-sided repair with terminal comparison price L per label
and a list tournament with ordinary and recursive charges. -/
theorem combine (a K L n k b entries budget : Rat)
    (apos : 0 ≤ a) (kpos : 0 ≤ k) (bpos : 0 ≤ b)
    (ep : 0 ≤ entries) (price : a*L ≤ K)
    (cost : budget ≤ 3*n + L*entries + b*L*k) :
    a*budget ≤ 3*a*n + K*entries + b*K*k := by
  have := Rat.mul_le_mul_of_nonneg_left cost apos
  have := Rat.mul_le_mul_of_nonneg_right price ep
  have := Rat.mul_le_mul_of_nonneg_right price (Rat.mul_nonneg bpos kpos)
  grind

end LinearMatroid.RecordRate
