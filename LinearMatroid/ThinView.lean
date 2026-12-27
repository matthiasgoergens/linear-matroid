import LinearMatroid.ViewReplay

/-! One hidden sample. The entropy inequalities are hypotheses.
All scalar calculations are over rationals. -/
namespace LinearMatroid.ThinView

/-- Bound the weighted loss by the largest exposure of a coordinate. -/
theorem exposure {α : Type} (xs : List α) (w p : α → Rat) (b : Rat)
    (nn : ∀ x ∈ xs, 0 ≤ w x) (cap : ∀ x ∈ xs, p x ≤ b) :
    (xs.map (fun x => p x * w x)).sum ≤ b * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := Rat.mul_nonneg (show 0 ≤ b-p x by have := cap x (by simp); grind)
      (nn x (by simp))
    specialize ih (fun i hi => nn i (by simp [hi])) (fun i hi => cap i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons]
    grind

/-- A uniform first success in the d-set gives a lower bound even
when membership in the unthinned mask is arbitrarily dependent. -/
theorem witness {α : Type} (xs : List α) (w p : α → Rat) (a : Rat)
    (nn : ∀ x ∈ xs, 0 ≤ w x) (covered : ∀ x ∈ xs, a ≤ p x) :
    a * (xs.map w).sum ≤ (xs.map (fun x => p x * w x)).sum := by
  have h := exposure xs w (fun x => -p x) (-a) nn (by
    intro x hx
    have := covered x hx
    grind)
  have eq (ys : List α) : (ys.map (fun x => -p x * w x)).sum =
      - (ys.map (fun x => p x * w x)).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp only [List.map_cons,List.sum_cons]; grind
  rw [eq] at h
  grind

/-- The entropy of the whole comparison transcript is squeezed
between the light-report bound and the one-view replay bound. -/
theorem squeeze (a b m V Q L H privateH info fee overhead : Rat)
    (hit : a ≤ 1) (rate : 0 ≤ b) (small : b ≤ 1) (pos : 0 ≤ m)
    (nnQ : 0 ≤ Q) (output : m*(V-Q) ≤ H)
    (code : privateH ≤ m*(V-a*(V-Q-L))+overhead)
    (chain : H = privateH + info)
    (contract : info ≤ b*H + fee) :
    m*(a-b)*V ≤ m*(2*Q+a*L) + overhead + fee := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-b by grind)
    (show 0 ≤ H-m*(V-Q) by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1-a+b by grind) pos) nnQ
  grind

end LinearMatroid.ThinView
