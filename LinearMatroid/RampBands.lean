import Std

namespace LinearMatroid.RampBands

/-- Opposite sides of the threshold, each with a safety margin. -/
theorem separation (x y t d : Rat) (high : t+d ≤ x) (low : y ≤ t-d) :
    2*d ≤ x-y := by grind

theorem stable (x y t d : Rat) (pos : 0 < d)
    (high : t+d ≤ x) (low : y ≤ t-d) (near : x-y ≤ d) : False := by
  have := separation x y t d high low
  grind

/-- Decreasing prices with a factor of at least four, starting
at or below the maximum m. -/
inductive Prices : Rat → List Rat → Prop
| nil {m} (pos : 0 ≤ m) : Prices m []
| cons {m p xs} (le : p ≤ m) (rest : Prices (p/4) xs) : Prices m (p :: xs)

theorem geometric {m : Rat} {xs : List Rat} (ps : Prices m xs) :
    xs.sum ≤ 4*m/3 := by
  induction ps with
  | nil => simp only [List.sum_nil]; grind
  | cons le rest ih => simp only [List.sum_cons]; grind

end LinearMatroid.RampBands
