import LinearMatroid.ReadDivergence

namespace LinearMatroid.AdaptiveSources

/-- An outside threshold of a small group cannot inherit a requested source. -/
theorem fresh {α : Type} (requested localSet small : α → Prop) (src : α → α)
    (extend : ∀ y, requested (src y) → small (src y) → localSet y)
    (y : α) (outside : ¬ localSet y) (h : small (src y)) : ¬ requested (src y) :=
  fun req => outside (extend y req h)

/-- Fix an ordered pair. Both orientations can charge it in a round,
but retaining requests prevents any repetition in a later round. -/
theorem uniqueRound (req pays : Nat → Prop)
    (keep : ∀ t, req t → req (t+1))
    (add : ∀ t, pays t → req (t+1))
    (new : ∀ t, pays t → ¬ req t)
    {a b : Nat} (ha : pays a) (hb : pays b) : a = b := by
  have after : ∀ i j, pays i → i < j → req j := by
    intro i j hi h
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst j; exact add i hi
      · exact keep j (ih (by omega))
  rcases Nat.lt_trichotomy a b with l | e | l
  · exact False.elim (new b hb (after a b ha l))
  · exact e
  · exact False.elim (new a ha (after b a hb l))

/-- For a fixed message, q is the source distribution on predicted
reports and p the target mass in the rounded brackets. On reports
with q ≥ t and p ≤ t² the total target mass is at most t. -/
theorem commonMass {α : Type} (p q : α → Rat) (t : Rat) (ht : 0 ≤ t)
    (xs : List α) (cap : (xs.map q).sum ≤ 1)
    (rare : ∀ x ∈ xs, p x ≤ t*t) (common : ∀ x ∈ xs, t ≤ q x) :
    (xs.map p).sum ≤ t := by
  suffices (xs.map p).sum ≤ t * (xs.map q).sum by
    have := Rat.mul_nonneg ht (show 0 ≤ 1 - (xs.map q).sum by grind)
    grind
  clear cap
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := rare x (by simp)
    have b := Rat.mul_nonneg ht (show 0 ≤ q x - t by have := common x (by simp); grind)
    have c := ih (fun y h => rare y (by simp [h])) (fun y h => common y (by simp [h]))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- After sending one report per selected target, test each
destination only at its largest selected scale. -/
theorem gain (r a y w info extra : Rat) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (scales : a ≤ 2*y) (cost : extra ≤ 2*w) (test : y ≤ 8*r*info) :
    a - 64*r*w ≤ 16*r*(info-extra) := by
  have := Rat.mul_nonneg hr (show 0 ≤ 4*w-extra by
    grind)
  grind

/-- Work and losses divided by J, after coverage and thinning. -/
theorem absorb (work base loss sparse : Rat) (_h : 0 ≤ base)
    (bill : work ≤ base + 2*(loss+sparse))
    (small : loss ≤ base + work/16)
    (thin : sparse ≤ base + work/8) : work ≤ 8*base := by grind

end LinearMatroid.AdaptiveSources
