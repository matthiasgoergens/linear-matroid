import Std

/-!
Scalar steps of GHOSTS.md. The matroid statements there are checked by
`check_ghost.py`, not here.
-/

namespace LinearMatroid.Ghosts

/-- The residual instance has the ghosts and at most as many natives. -/
theorem residual (ghosts natives : Nat) (h : natives ≤ ghosts) :
    ghosts + natives ≤ 2 * ghosts := by omega

/-- If a round costs `c` per label and passes a fraction `P` of the
labels to an instance of the same kind, the per-label cost `t`
satisfies `(1 - P) t ≤ c`. -/
theorem round (t c P : Rat) (h : t ≤ c + P * t) : (1 - P) * t ≤ c := by
  grind

/-- With at least a fraction `k` of the labels finishing in each round,
the same bound reads `k t ≤ c`. -/
theorem finish (t c P k : Rat) (ht : 0 ≤ t) (hk : P ≤ 1 - k)
    (h : t ≤ c + P * t) : k * t ≤ c := by
  have h1 : P * t ≤ (1 - k) * t := Rat.mul_le_mul_of_nonneg_right hk ht
  grind

end LinearMatroid.Ghosts
