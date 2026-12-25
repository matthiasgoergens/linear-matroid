import Std

/-! Persistent prices and first crossings in RANGE_RELEASE.md.
Heights grow from a leaf towards the root. Zero is the absent price. -/
namespace LinearMatroid.RangeRelease

/-- An earlier tag is either explicitly read above the chosen block
or covered by the representative of the chosen label. -/
theorem respect (a tag : Nat → Nat) (h b : Nat) (floor : Nat)
    (mono : ∀ i j, i ≤ j → j ≤ h → a i ≤ a j)
    (valid : ∀ i, i ≤ h → tag i ≤ a i)
    (read : ∀ i, b < i → i ≤ h → tag i ≤ floor)
    (hb : b ≤ h) (i : Nat) (hi : i ≤ h) :
    tag i ≤ max (a b) floor := by
  by_cases c : i ≤ b
  · exact Nat.le_trans (valid i hi) (Nat.le_trans (mono i b c hb) (Nat.le_max_left ..))
  · exact Nat.le_trans (read i (by omega) hi) (Nat.le_max_right ..)

/-- The new raw tag and retained ancestor tags protect every waiting label. -/
theorem protect {emitted raw above peak : Nat}
    (win : emitted ≤ max raw above) (localTag : raw ≤ peak)
    (ancestors : above ≤ peak) : emitted ≤ peak := by omega

private theorem crossing (a : Nat → Nat) (t j : Nat)
    (lo : a 0 < t) (hi : t ≤ a j) :
    ∃ k, k < j ∧ a k < t ∧ t ≤ a (k+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases c : a j < t
    · exact ⟨j, by omega, c, hi⟩
    · obtain ⟨k,h,u,v⟩ := ih (by omega)
      exact ⟨k,by omega,u,v⟩

/-- The threshold at the crossing is determined by the node and its ancestors.
This is why the charge is per node even for overlapping adaptive queries. -/
theorem charge (a tag : Nat → Nat) (h t : Nat)
    (valid : ∀ i, i ≤ h → tag i ≤ a i)
    (upper : ∀ i, i ≤ h → tag i ≤ t)
    (attained : ∃ i, i ≤ h ∧ tag i = t) (raised : a 0 < t) :
    ∃ k, k < h ∧ a k < t ∧ t ≤ a (k+1) ∧
      (∀ i, k < i → i ≤ h → tag i ≤ t) ∧
      (∃ i, k < i ∧ i ≤ h ∧ tag i = t) := by
  obtain ⟨j,hj,e⟩ := attained
  have v := valid j hj
  obtain ⟨k,hk,l,r⟩ := crossing a t j raised (by omega)
  exact ⟨k,by omega,l,r,fun i _ => upper i, j,hk,hj,e⟩

/-- Two distinct output packs in sorted order cannot both straddle t. -/
theorem onePack {t leftMax rightChild : Nat}
    (sorted : leftMax ≤ rightChild) (crossLeft : t ≤ leftMax)
    (crossRight : rightChild < t) : False := by omega

theorem band (f x y : Nat) :
    min (max f x) (max f y) = max f (min x y) := by omega

end LinearMatroid.RangeRelease
