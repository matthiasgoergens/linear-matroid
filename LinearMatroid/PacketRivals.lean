import Std

/-! One packet of a random permutation yields an observation for every
possible partner. Probabilities in the local identities are rational. -/
namespace LinearMatroid.PacketRivals

/-- Two possible placements of the other packet, holding all others fixed. -/
theorem covariance (t absent present : Rat) :
    (1-t)*absent*(1-(1-t)) + t*present*(0-(1-t)) =
    t*(1-t)*(absent-present) := by grind

/-- Expected rank loss when forcing the two inclusion bits to agree. -/
theorem merge (t a b c d : Rat) :
    ((1-t)^2*a + t*(1-t)*(b+c) + t^2*d) - ((1-t)*a + t*d) =
    t*(1-t)*(b+c-a-d) := by grind

/-- The rank of an order statistic minimising the beta moment is at an end. -/
theorem moment (p a : Nat) (ha : 1 ≤ a) (hp : a < p) :
    p-1 ≤ a*(p-a) := by
  have h := Nat.mul_le_mul_right (p-a-1) ha
  rw [Nat.one_mul] at h
  have eq : a*(p-a) = a*(p-a-1)+a := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

/-- A connected piece has a rival above the detection threshold. -/
theorem detectable (weights : List Rat) (t : Rat)
    (enough : (weights.length : Rat) * (4*t) ≤ weights.sum)
    (ne : weights ≠ []) :
    ∃ w ∈ weights, 4*t ≤ w := by
  apply Classical.byContradiction
  intro h
  have low : ∀ w ∈ weights, w < 4*t := by
    intro w hw
    have hv : ¬ 4*t ≤ w := fun a => h ⟨w,hw,a⟩
    grind
  have le : ∀ xs : List Rat, (∀ w ∈ xs, w < 4*t) →
      xs.sum ≤ (xs.length : Rat) * (4*t) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro sub
      have := sub a (by simp)
      specialize ih (fun w hw => sub w (by simp [hw]))
      simp only [List.sum_cons, List.length_cons, Rat.natCast_add]
      grind
  cases weights with
  | nil => contradiction
  | cons a xs =>
    have := low a (by simp)
    specialize le xs (fun w hw => low w (by simp [hw]))
    simp only [List.sum_cons, List.length_cons, Rat.natCast_add] at enough
    grind

/-- Row perturbation and sampling error are both measured at the clean endpoint. -/
theorem decideEdge (ideal actual estimate t : Rat)
    (model : actual - ideal < t ∧ ideal - actual < t)
    (sample : estimate - actual ≤ t ∧ actual - estimate ≤ t) :
    (ideal = 0 → estimate < 2*t) ∧ (4*t ≤ ideal → 2*t ≤ estimate) := by grind

/-- Sum of D(D+1) over all halving rounds is at most 2d². -/
theorem budget (d : Nat) (hd : 2 ≤ d) :
    d*(d+1) + 2*(d/2)^2 ≤ 2*d^2 := by
  have le := Nat.mul_le_mul (show 2*(d/2) ≤ d by omega) (show 2*(d/2) ≤ d by omega)
  have h := Nat.mul_le_mul_right d hd
  grind

end LinearMatroid.PacketRivals
