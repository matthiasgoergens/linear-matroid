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

namespace LinearMatroid.HeatWindows

/-- Charge a negative term to the endpoint of larger deviation.
x and y are score and gradient distances, R and S endpoint deviations.
The local profile bound is needed only within distance 4R. -/
theorem local_deficit (x y l R S q : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (lip : 8*x ≤ l) (tri : l ≤ y+R+S) (order : S ≤ R)
    (localBound : l ≤ 4*R → x ≤ q) :
    x*x - y*y ≤ q*q := by
  by_cases h : l ≤ 4*R
  · have := localBound h
    have := Rat.mul_nonneg (show 0 ≤ q-x by grind) (show 0 ≤ q+x by grind)
    have := Rat.mul_nonneg hy hy
    grind
  · have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)
    have := Rat.mul_nonneg hq hq
    grind

/-- Bound a row of charged Hessian terms by its diagonal times its
own deficit cap. Each pair is assigned to just one row. -/
theorem local_row (cap diag : Rat) (hc : 0 ≤ cap) (es : List (Rat × Rat))
    (h : ∀ e ∈ es, 0 ≤ e.1 ∧ e.2 ≤ cap)
    (bound : (es.map Prod.fst).sum ≤ diag) :
    (es.map (fun e => e.1*e.2)).sum ≤ diag*cap := by
  induction es generalizing diag with
  | nil =>
    simp at bound
    simpa using Rat.mul_nonneg bound hc
  | cons e es ih =>
    obtain ⟨hw,hg⟩ := h e (by simp)
    simp only [List.map_cons, List.sum_cons] at bound ⊢
    have := ih (diag-e.1) (fun x hx => h x (by simp [hx])) (by grind)
    have := Rat.mul_nonneg hw (show 0 ≤ cap-e.2 by grind)
    grind

/-- The reciprocal jitter in the diagonal cancels one width factor.
a is w+h, r the mean squared relative deviation, d the jitter. -/
theorem local_mean (a τ r d inv : Rat)
    (ha : 0 ≤ a) (hi : 0 ≤ inv) (ht : 0 ≤ τ)
    (jitter : d = τ*a) (recip : inv*d ≤ 1) (moment : r ≤ τ*τ) :
    inv*(a*a*r) ≤ τ*a := by
  have := Rat.mul_nonneg (Rat.mul_nonneg hi (Rat.mul_nonneg ha ha))
    (show 0 ≤ τ*τ-r by grind)
  have := Rat.mul_nonneg (show 0 ≤ 1-inv*d by grind) (Rat.mul_nonneg ht ha)
  subst d
  grind

end LinearMatroid.HeatWindows

namespace LinearMatroid.HeatWindows

/-- Outside the neighbourhood a positive deficit requires a large
displacement. The score at the charged endpoint is zero. -/
theorem outside (a x y l R S : Rat)
    (lip : 8*x ≤ l) (tri : l ≤ y+R+S) (order : S ≤ R)
    (positive : 0 ≤ y ∧ y < x) (gap : 0 < x → a ≤ 64*l) :
    a ≤ 256*R := by
  have := gap (by grind)
  grind

/-- In the sparse case, each of the two regions receives up to
one quarter of the total centre mass as a jitter allowance. -/
theorem regions (inside outsideMass W centreMass : Rat)
    (i : 4*inside ≤ centreMass) (o : 4*outsideMass ≤ centreMass)
    (centres : centreMass ≤ 4*W) :
    W + inside + outsideMass ≤ 3*W := by grind

/-- With all constants absorbed into the price p, a sufficient
number of retained labels pays both overheads simultaneously. -/
theorem pay (n p u F : Rat) (hu : 0 ≤ u) (count : n ≤ p*u)
    (ratio : p ≤ 2*F) : n + p*u ≤ 4*F*u := by
  have := Rat.mul_le_mul_of_nonneg_right ratio hu
  grind

end LinearMatroid.HeatWindows
