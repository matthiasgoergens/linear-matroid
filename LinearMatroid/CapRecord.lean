import LinearMatroid.FourReferences

namespace LinearMatroid.CapRecord

/-- The change in the cap budget for a single split. -/
theorem cut (u v b : Nat) (large : 2*b ≤ u+v) :
    min u b + min v b = min (u+v) b + min (min u v) b := by omega

/-- A dyadic scale just below the small side loses at most a factor two
if the cap is chosen below that side. -/
theorem scale (u v b : Nat) (small : b ≤ min u v) (near : min u v < 2*b) :
    min u v ≤ 2 * (min u b + min v b - min (u+v) b) := by omega

/-- Truncation is subadditive even when some coordinates are removed. -/
theorem partition (ms : List Nat) (b q : Nat) :
    min (ms.sum + q) b ≤ (ms.map (fun x => min x b)).sum + q := by
  induction ms with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons]
    omega

/-- The general record inequality. Parent and children carry the
same cap coefficient, even if their matroids are unrelated. -/
theorem charge (n q parent children w w' move cost errors spill d η γ : Rat)
    (bill : d*n - γ*parent + η*w ≤
      cost + errors + spill + d*(n-q) - γ*children + η*w')
    (variance : w' + move ≤ w + spill) (pos : 0 ≤ η) :
    d*q + γ*(children-parent) + η*move ≤ cost + errors + (1+η)*spill := by
  have := Rat.mul_le_mul_of_nonneg_left variance pos
  grind

theorem reports (q parent children move cost errors spill d η γ : Rat)
    (bill : d*q + γ*(children-parent) + η*move ≤ cost + errors + (1+η)*spill)
    (sub : parent ≤ children + q) (cap : 0 ≤ γ)
    (pos : 0 ≤ η) (nonneg : 0 ≤ move) (force : spill ≤ errors) :
    (d-γ)*q ≤ cost + (2+η)*errors := by
  have := Rat.mul_le_mul_of_nonneg_left sub cap
  have := Rat.mul_nonneg pos nonneg
  have := Rat.mul_le_mul_of_nonneg_left force pos
  grind

/-- The small discount fits in the sampling margin. -/
theorem sample (m r tax fee q : Rat) (size : 0 ≤ m)
    (low : m/2 - 2*(1+1/256)*r + m/128 ≤ q)
    (upper : q ≤ fee*m + tax + m/4096)
    (budget : fee ≤ 1/512) (pos : 0 ≤ tax) :
    251/1000*m ≤ r+tax := by
  have := Rat.mul_le_mul_of_nonneg_right budget size
  grind

/-- Removing the largest part pays for a capped volume of all
other parts, up to a factor two when every part is small. -/
theorem fragments (n b largest rest : Nat) (big : 2*b ≤ n)
    (allSmall : largest < b → n = largest + rest) :
    rest ≤ 2 * (min largest b + rest - min n b) := by
  by_cases h : largest < b
  · specialize allSmall h
    omega
  omega

end LinearMatroid.CapRecord
