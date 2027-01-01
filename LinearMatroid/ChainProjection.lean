import Std

/-! Counting paths in projected sums. A coordinate in this list is
either a visible bit or an entire jump of one chain. -/
namespace LinearMatroid.ChainProjection

/-- A different greedy vector cannot tie a linear objective that
strictly rewards its prefixes. Store nonnegative prefix deficits
in order, including the full set. -/
theorem noDeficit (ds : List Nat) (tight : ds.sum = 0) :
    ∀ d ∈ ds, d = 0 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp at tight
    simp [tight.1]
    exact ih tight.2

/-- On an interval of interpolation with a fixed optimal chain,
a marginal changes by the length times the change of perturbation
across the corresponding jump. -/
theorem affine (a b s t u v : Int) :
    ((b+v*t)-(a+v*s)) - ((b+u*t)-(a+u*s)) = (v-u)*(t-s) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- Choose the cheaper side of a discrepancy colouring. -/
theorem complement (full part : Int) :
    max (full-2*(full-part)) (2*(full-part)-full) =
    max (full-2*part) (2*part-full) := by omega

/-- One step of repair at p = 1/(2d), with d the next scale.
The error allowance doubles while the scale takes a square root. -/
theorem shrink (V W K d : Rat) (hd : 0 < d)
    (size : V ≤ 4*K*d*d) (step : W*d ≤ V+4*d*d*K) :
    W ≤ 4*(2*K)*d := by
  apply Rat.le_of_mul_le_mul_right _ hd
  grind

end LinearMatroid.ChainProjection
