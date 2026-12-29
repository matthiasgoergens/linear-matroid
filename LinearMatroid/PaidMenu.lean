import Std

/-! Transfer from a sorted sample to a paid plan with local alternatives. -/
namespace LinearMatroid.PaidMenu
variable {α : Type}

/-- The witness for the chosen option is part of a larger bundle
covering all the alternatives at this draw. -/
theorem escape (allowed : List α → Prop) (record witness bundle paid : List α)
    (down : ∀ s t, s ⊆ t → allowed t → allowed s)
    (good : allowed record) (bad : ¬allowed witness)
    (part : witness ⊆ bundle) (covered : witness ⊆ record ++ paid) :
    ∃ x ∈ bundle, x ∈ paid := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply down _ _ _ good
  intro x hx
  exact (List.mem_append.mp (covered hx)).resolve_right (fun m => h ⟨x, part hx, m⟩)

/-- Count positions, even with repeated target labels. -/
theorem transfer (bundles : List (List α)) (ignored outstanding : List α)
    (distinct : bundles.flatten.Nodup)
    (hit : ∀ b ∈ bundles, ∃ x ∈ b, x ∈ ignored ++ outstanding)
    (selected free : Nat) (split : selected ≤ free + bundles.length) :
    selected ≤ free + ignored.length + outstanding.length := by
  suffices bundles.length ≤ (ignored ++ outstanding).length by
    rw [List.length_append] at this
    omega
  suffices ∃ ys : List α, ys.Sublist bundles.flatten ∧ ys ⊆ ignored ++ outstanding ∧
      ys.length = bundles.length by
    obtain ⟨ys, hs, hy, e⟩ := this
    exact e ▸ (distinct.sublist hs).length_le_of_subset hy
  clear distinct split
  induction bundles with
  | nil => exact ⟨[], by simp⟩
  | cons b bs ih =>
    obtain ⟨x, hx, hm⟩ := hit b (by simp)
    obtain ⟨ys, hs, hy, e⟩ := ih (fun _ m => hit _ (List.mem_cons_of_mem _ m))
    have one : [x].Sublist b := by simpa using hx
    exact ⟨x :: ys, by simpa using one.append hs, by simp [hm, hy], by simp [e]⟩

/-- A previously acceptable row that now fails has a surviving hidden key. -/
theorem missed (allowed : List α → Prop) (before after hidden : List α)
    (down : ∀ s t, s ⊆ t → allowed t → allowed s)
    (good : allowed before) (bad : ¬allowed after)
    (cover : after ⊆ before ++ hidden) : ∃ x ∈ after, x ∈ hidden :=
  escape allowed before after after hidden down good bad (by simp) cover

/-- Counts normalised by sample or population size as appropriate. -/
theorem score (opt grid selected fee free ignored outstanding best loss actual e : Rat)
    (rounding : opt - 2*e ≤ grid) (qualifies : grid ≤ selected - fee)
    (draws : selected ≤ free + ignored + outstanding)
    (small : ignored ≤ e) (learn : outstanding ≤ e)
    (uniform : free ≤ best + e) (recover : best - fee - loss ≤ actual)
    (bound : loss ≤ e) :
    opt - 6*e ≤ actual := by grind

theorem truncateGain (expected tail retained cap cost price margin : Rat)
    (gain : margin ≤ expected) (split : expected ≤ retained + tail)
    (trunc : tail * cap ≤ cost) (budget : 2*cost ≤ margin*cap)
    (positive : 0 < cap) (cheap : 2*price < margin) :
    price < retained := by
  have := Rat.mul_lt_mul_of_pos_right cheap positive
  apply Classical.byContradiction
  intro no
  have := Rat.mul_le_mul_of_nonneg_right (show retained ≤ price by grind)
    (Rat.le_of_lt positive)
  have := Rat.mul_le_mul_of_nonneg_right (show margin ≤ retained + tail by grind)
    (Rat.le_of_lt positive)
  grind

end LinearMatroid.PaidMenu
