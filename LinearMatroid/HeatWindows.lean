import Std

namespace LinearMatroid.HeatWindows

/-- Unsquared triangle inequalities for the far pair case.
x bounds the score distance, y is the gradient distance, d is
one jitter amplitude. Here l denotes the distance at time zero. -/
theorem far (x y d l : Rat) (hx : 0 ≤ x) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (lip : 16*x ≤ 2*l+d) (good : l ≤ 2*y) :
    x*x ≤ y*y+d*d := by
  have h1 := Rat.mul_nonneg (show 0 ≤ y+d-2*x by grind)
    (show 0 ≤ y+d+2*x by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ y by grind) hd
  have h3 := Rat.mul_nonneg hx hx
  have h4 : 0 ≤ (y-d)*(y-d) := by
    by_cases h : d ≤ y
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have := Rat.mul_nonneg (show 0 ≤ d-y by grind) (show 0 ≤ d-y by grind)
      grind
  grind

/-- An edge in the Hessian sum. Incident charges allow double
counting an edge whose two endpoints are both bad. -/
structure Pair where
  weight : Rat
  gap : Rat
  leftBad : Bool
  rightBad : Bool

def debit (e : Pair) : Rat :=
  (if e.leftBad then e.weight else 0) + (if e.rightBad then e.weight else 0)

def Valid (cap : Rat) (e : Pair) : Prop :=
  0 ≤ e.weight ∧ -cap ≤ e.gap ∧
    (e.leftBad = false → e.rightBad = false → 0 ≤ e.gap)

theorem charge (cap : Rat) (hc : 0 ≤ cap) (es : List Pair)
    (h : ∀ e ∈ es, Valid cap e) :
    -cap * (es.map debit).sum ≤ (es.map (fun e => e.weight*e.gap)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨hw,hg,good⟩ := h e (by simp)
    have a := Rat.mul_nonneg hw (show 0 ≤ e.gap+cap by grind)
    have b := Rat.mul_nonneg hw hc
    have clean : e.leftBad = false → e.rightBad = false → 0 ≤ e.weight*e.gap :=
      fun x y => Rat.mul_nonneg hw (good x y)
    simp only [List.map_cons, List.sum_cons, debit]
    cases hl : e.leftBad <;> cases hr : e.rightBad <;> simp <;> grind

/-- Width pruning. A retained label has width at most one unit. -/
theorem retain (total lost cost δ n kept : Rat) (pos : 0 < δ)
    (mass : n ≤ 2*total) (cap : total-lost ≤ kept)
    (discard : δ*lost ≤ 2*cost) (budget : 8*cost ≤ δ*total) :
    3*n ≤ 8*kept := by
  by_cases h : 4*lost ≤ total
  · grind
  · have := Rat.mul_pos pos (show 0 < 4*lost-total by grind)
    grind

end LinearMatroid.HeatWindows
