import LinearMatroid.SharedReps

/-! Propagate lower representatives through known comparisons.
Ranks start at one, with zero reserved for a missing representative. -/
namespace LinearMatroid.AdaptiveTrees
variable {V : Type}

def key (pred : V → List V) (d : V → Nat) (x : V) :=
  ((pred x).map d).foldr max 0

theorem bound (pred : V → List V) (d : V → Nat) (x : V) (b : Nat) :
    key pred d x ≤ b ↔ ∀ z ∈ pred x, d z ≤ b := by
  unfold key
  induction pred x with
  | nil => simp
  | cons a xs ih => simp [Nat.max_le, ih]

theorem monotone (pred : V → List V) (d : V → Nat) (x y : V)
    (sub : ∀ z ∈ pred x, z ∈ pred y) : key pred d x ≤ key pred d y := by
  apply (bound _ _ _ _).mpr
  intro z hz
  exact (bound pred d y _).mp (Nat.le_refl _) z (sub z hz)

theorem noWitness (pred : V → List V) (d r : V → Nat) (x y : V)
    (self : y ∈ pred y) (link : ∀ z ∈ pred x, d z ≤ r x)
    (rev : key pred d y ≤ key pred d x) (u : Nat) (up : r x ≤ u) :
    ¬ u < d y := by
  have a := (bound pred d y _).mp rev y self
  have b := (bound pred d x _).mpr link
  omega

/-- Each triple records covered mass, endpoint charge and a miss indicator. -/
theorem score (pairs : List (Nat × Nat × Nat)) (threshold total : Nat)
    (localBound : ∀ p ∈ pairs, p.1 ≤ threshold + p.2.1 + total * p.2.2) :
    (pairs.map Prod.fst).sum ≤ pairs.length * threshold +
      (pairs.map (fun p => p.2.1)).sum + total * (pairs.map (fun p => p.2.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have one := localBound p (by simp)
    specialize ih (fun q h => localBound q (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

theorem retention (n b heavy : Nat) (run : 2*b ≤ n) (pos : 0 < b)
    (cost : 2*b*heavy ≤ n) :
    b*(heavy + n/(2*b)) ≤ n ∧ n ≤ 4*b*(n/(2*b)) := by
  have lo := Nat.mul_div_le n (2*b)
  have hi := Nat.lt_mul_div_succ n (show 0 < 2*b by omega)
  have nonzero : 1 ≤ n/(2*b) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have ge := Nat.mul_le_mul_left b nonzero
  rw [Nat.mul_add]
  rw [Nat.mul_succ] at hi
  simp only [Nat.mul_assoc, Nat.mul_one] at *
  omega

end LinearMatroid.AdaptiveTrees
