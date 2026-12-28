import LinearMatroid.PosetCut

/-! Pathwise charges for probing both endpoints of a scan obstruction. -/
namespace LinearMatroid.PairedProbe

/-- A lower obligation that survives still identifies the new open
bracket. The comparison key is at t. -/
theorem lower (a b t target : Nat) (inside : a < t ∧ t < b)
    (valid : target < t) (pending : ¬ target ≤ a) :
    a < target ∧ target < b := by omega

theorem upper (a b t target : Nat) (inside : a < t ∧ t < b)
    (valid : t < target) (pending : ¬ b ≤ target) :
    a < target ∧ target < b := by omega

/-- Either the open bracket contains one of the outstanding targets
or the bounds now certify both sides. Missing obligations can be
represented by exterior sentinels. -/
theorem pending (a b t left right : Nat) (inside : a < t ∧ t < b)
    (valid : left < t ∧ t < right) :
    (a < left ∧ left < b) ∨ (a < right ∧ right < b) ∨
    (left ≤ a ∧ b ≤ right) := by omega

/-- Relations from a changing poset only need to be retained on
rounds that actually produce a witness. -/
theorem retain {α : Type} (P D R : α → α → Prop) (l u t : α → Nat)
    (x y : α) (keep : ∀ i j, PosetCut.residual P D i j → R i j)
    (obs : (∃ i, PosetCut.residual P D i y ∧ l y ≤ t i) ∨
      (∃ i, PosetCut.residual P D y i ∧ t i ≤ u y) ∨
      (PosetCut.residual P D y x ∧ l x ≤ u y)) :
    (∃ i, R i y ∧ l y ≤ t i) ∨ (∃ i, R y i ∧ t i ≤ u y) ∨
    (R y x ∧ l x ≤ u y) := by
  rcases obs with ⟨i,h,e⟩ | ⟨i,h,e⟩ | ⟨h,e⟩
  · exact Or.inl ⟨i,keep i y h,e⟩
  · exact Or.inr (Or.inl ⟨i,keep y i h,e⟩)
  exact Or.inr (Or.inr ⟨keep y x h,e⟩)

/-- Counts in a common unit. Rounds choose at least one unready key,
with at most three one-time charges per label. V includes both probes.
B absorbs the private records except unary update counts. -/
theorem budget (V rounds n h hits B : Nat)
    (two : V ≤ 2 * rounds)
    (covered : rounds ≤ 3*n + h*hits)
    (paid : 8*h*hits ≤ B + 2*V) :
    V ≤ 12*n + B := by
  rw [Nat.mul_assoc 8 h hits] at paid
  omega

end LinearMatroid.PairedProbe
