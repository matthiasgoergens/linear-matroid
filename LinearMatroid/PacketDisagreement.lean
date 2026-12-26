import LinearMatroid.PacketSplice

/-! Independent moves between two clocks, with all other labels fixed. -/
namespace LinearMatroid.PacketDisagreement
open Classical PacketSplice SwapComponents
noncomputable section
variable {α : Type} {p : α → α → Prop} {M : Rank α}

def clock (p : α → α → Prop) (w t : α → Nat) (a : List α)
    (keep : Mask α) (z : α) : Nat :=
  if z ∈ a ∧ keep z then t z else liftTime p w t a z

theorem cube {n : Nat} {id w t : α → Nat}
    (cap : ∀ z, id z < n) (base : valid p id)
    (actual : valid p w) (tr : ∀ x y z, p x y → p y z → p x z)
    (high : ∀ z, t z ≤ w z) (mono : ∀ x y, p x y → t x ≤ t y)
    (a : List α) (safe : ∀ x ∈ a, ∀ y ∈ a, p x y → w x ≤ t y)
    (diff : ∀ x ∈ a, ¬win M w x ∧ win M (key n id t) x)
    (keep : Mask α) :
    valid p (key n id (clock p w t a keep)) ∧
    (∀ x ∈ a, win M (key n id (clock p w t a keep)) x ↔ keep x) ∧
    (∀ x ∉ a, clock p w t a keep x = liftTime p w t a x) := by
  let s := clock p w t a keep
  have lo (z : α) : t z ≤ s z := by
    unfold s clock; split
    · exact Nat.le_refl _
    · exact (bounds p w t a z).1
  have mid (z : α) : s z ≤ liftTime p w t a z := by
    unfold s clock; split
    · exact (bounds p w t a z).1
    · exact Nat.le_refl _
  have hi (z : α) : liftTime p w t a z ≤ w z := by
    apply upper _ _ _ _ _ _ (high z)
    intro x _ h
    exact h.elim (fun e => Nat.le_of_eq (congrArg w e)) (fun e => Nat.le_of_lt (actual.2 _ _ e))
  refine ⟨legal cap base s ?_,?_,fun x hx => by simp [clock,hx]⟩
  · intro x y xy
    apply Nat.le_trans (mid x)
    unfold s clock
    split
    next h =>
      apply upper _ _ _ _ _ _ (mono x y xy)
      intro z hz e
      exact safe z hz y h.1 (e.elim (fun eq => eq.symm ▸ xy) (fun zx => tr z x y zx xy))
    · exact monotone p w t a tr mono x y xy
  · intro x hx
    change win M (key n id s) x ↔ keep x
    constructor
    · intro won
      refine Classical.byContradiction fun no => ?_
      have eq : s x = w x := by
        simp only [s,clock,no,and_false,ite_false]
        exact Nat.le_antisymm (hi x) ((bounds p w t a x).2 x hx (.inl rfl))
      apply (diff x hx).1
      refine Rank.smaller (B := fun z => key n id s z < key n id s x) ?_ won
      intro z hz
      have := Nat.le_trans (mid z) (hi z)
      exact (lt cap s z x).mpr (.inl (by omega))
    · intro yes
      have eq : s x = t x := by simp [s,clock,hx,yes]
      refine Rank.smaller (B := fun z => key n id t z < key n id t x) ?_ (diff x hx).2
      intro z hz
      have := lo z
      rw [lt cap] at hz ⊢
      omega

/-- Every arc protected by a rectangle remains ordered throughout. -/
theorem protectedArc {n : Nat} {id w t s : α → Nat} (cap : ∀ z, id z < n)
    (lo : ∀ z, t z ≤ s z) (hi : ∀ z, s z ≤ w z)
    {x y : α} (sep : w x < t y) :
    key n id s x < key n id s y := by
  exact (lt cap s x y).mpr (.inl (Nat.lt_of_le_of_lt (hi x)
    (Nat.lt_of_lt_of_le sep (lo y))))

/-- Combine the two independent estimates for each colour.
The summed packet error can be larger than a single batch gain. -/
theorem budget {miss ignored h d e fee : Nat}
    (batch : miss ≤ ignored + h*d)
    (packets : miss ≤ ignored + h*(2*e+fee)) :
    miss ≤ ignored + h * min d (2*e+fee) := by
  rcases Nat.le_total d (2*e+fee) with h|h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

theorem cut {total left right width : Nat}
    (split : total = left + right) (middle : left ≤ right + width)
    (middle' : right ≤ left + width) : total ≤ 2 * min left right + width := by
  omega

end
end LinearMatroid.PacketDisagreement
