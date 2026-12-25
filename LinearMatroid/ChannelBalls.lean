import Std

namespace LinearMatroid.ChannelBalls

/-- Squared norm of a difference of two nested averages. The two
inner products use the covariance rows against the difference of
the averaging vectors. -/
theorem energy (x y z bound : Rat) (identity : z = x-y)
    (upper : x ≤ bound) (lower : -bound ≤ y) : z ≤ 2*bound := by grind

/-- A chain of movements bounded by (j+1) r^j, starting at j=0.
Here j is the current index and p=r^j. -/
inductive Chain (r : Rat) : Rat → Rat → Rat → Prop
| stop (j p : Rat) : Chain r j p 0
| step {j p x rest} (small : x ≤ (j+1)*p)
    (tail : Chain r (j+1) (p*r) rest) : Chain r j p (x+rest)

theorem length {r j p x : Rat} (h : Chain r j p x)
    (hr : 0 ≤ r) (lt : r < 1) (hj : 0 ≤ j) (hp : 0 ≤ p) :
    (1-r)*(1-r)*x ≤ p*(1+j*(1-r)) := by
  induction h with
  | stop j p =>
    have a := Rat.mul_nonneg hj (show 0 ≤ 1-r by grind)
    have b := Rat.mul_nonneg hp (show 0 ≤ 1+j*(1-r) by grind)
    grind
  | @step j p x rest small tail ih =>
    have u := ih (by grind) (Rat.mul_nonneg hp hr)
    have v := Rat.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ 1-r by grind)
    have w := Rat.mul_nonneg v (show 0 ≤ (j+1)*p-x by grind)
    grind

/-- If a peeled ball costs at most epsilon times its volume in
boundary vertices, the same ratio holds over the whole peeling. -/
theorem peel (e : Rat) (xs : List (Rat × Rat))
    (localBound : ∀ a ∈ xs, a.2 ≤ e*a.1) :
    (xs.map Prod.snd).sum ≤ e * (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := localBound a (by simp)
    have t := ih (fun b hb => localBound b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    grind

end LinearMatroid.ChannelBalls
