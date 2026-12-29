import Std

/-! On K independent parallel pairs compare the whole-pair test
to the test with a chosen subset of first endpoints flipped. -/
namespace LinearMatroid.FrontierSlopes

variable {ι : Type}

def gain (full : Bool) (a : Rat) := if full then a else 1-a

def bill (xs : List ι) (word : ι → Bool) (a : ι → Rat) :=
  (xs.map fun i => max 0 (gain (word i) (a i))).sum

/-- Flipping every first endpoint with positive gain witnesses the bill.
The upper bound is the excess at the whole-pair word. -/
theorem charge (xs : List ι) (word : ι → Bool) (a : ι → Rat) (d : Rat)
    (valid : ∀ flip : ι → Bool,
      (xs.map fun i => if flip i then gain (word i) (a i) else 0).sum ≤ d) :
    bill xs word a ≤ d := by
  let flip := fun i => decide (0 ≤ gain (word i) (a i))
  have e (i) : max 0 (gain (word i) (a i)) =
      if flip i then gain (word i) (a i) else 0 := by
    simp only [flip,decide_eq_true_eq]
    split <;> grind
  simpa only [bill,e] using valid flip

def mag (v : Rat) := if 0 ≤ v then v else -v

theorem coordinate (a v : Rat) (lo : -1 ≤ v) (hi : v ≤ 1) :
    mag v + v*(2*a-1) ≤ 2 * max 0 (gain (decide (0 ≤ v)) a) := by
  by_cases h : 0 ≤ v
  · simp [mag,gain,h]
    by_cases t : 0 ≤ a
    · have := Rat.mul_nonneg (show 0 ≤ 1-v by grind) t
      grind
    have := Rat.mul_nonneg h (show 0 ≤ -a by grind)
    grind
  simp [mag,gain,h]
  by_cases t : a ≤ 1
  · have := Rat.mul_nonneg (show 0 ≤ 1+v by grind) (show 0 ≤ 1-a by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ -v by grind) (show 0 ≤ a-1 by grind)
  grind

def dot (xs : List ι) (v a : ι → Rat) :=
  (xs.map fun i => v i * (2*a i-1)).sum

theorem aggregate (xs : List ι) (v a : ι → Rat)
    (box : ∀ i ∈ xs, -1 ≤ v i ∧ v i ≤ 1) :
    (xs.map fun i => mag (v i)).sum + dot xs v a ≤
      2 * bill xs (fun i => decide (0 ≤ v i)) a := by
  induction xs with
  | nil => simp [dot,bill]; grind
  | cons i xs ih =>
    have b := box i (by simp)
    have z := coordinate (a i) (v i) b.1 b.2
    have r := ih (fun j m => box j (by simp [m]))
    simp only [dot,bill,List.map_cons,List.sum_cons] at r ⊢
    grind

/-- Supply a cube direction whose centred dot product is at least
minus e for every menu slope, with l1 norm at least K-q. -/
theorem bound (xs : List ι) (v : ι → Rat) (q d e : Rat)
    (menu : (ι → Rat) → Prop)
    (box : ∀ i ∈ xs, -1 ≤ v i ∧ v i ≤ 1)
    (large : (xs.length : Rat) - q ≤ (xs.map fun i => mag (v i)).sum)
    (dual : ∀ a, menu a → -e ≤ dot xs v a)
    (approx : ∀ word : ι → Bool, ∃ a, menu a ∧ ∀ flip : ι → Bool,
      (xs.map fun i => if flip i then gain (word i) (a i) else 0).sum ≤ d) :
    (xs.length : Rat) ≤ q + 2*d + e := by
  obtain ⟨a,m,h⟩ := approx (fun i => decide (0 ≤ v i))
  have := aggregate xs v a box
  have := dual a m
  have := charge xs _ a d h
  grind
end LinearMatroid.FrontierSlopes
