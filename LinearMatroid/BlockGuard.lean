import LinearMatroid.BlockRestore

/-! One extension witnesses errors across all overlapping blocks. -/
namespace LinearMatroid.BlockGuard
open PacketSplice SwapComponents BlockRestore
variable {α ι : Type} {p : α → α → Prop}

/-- The excluded predecessors of all protected winners can be
pooled. No upper bound on the height of p is needed. -/
theorem splice {n : Nat} {id w t : α → Nat} (M : Rank α)
    (cap : ∀ z, id z < n) (base : valid p id)
    (actual : valid p w) (tr : ∀ a b c, p a b → p b c → p a c)
    (high : ∀ z, t z ≤ w z) (mono : ∀ a b, p a b → t a ≤ t b)
    (B : ι → Mask α) (good guard : Mask α) (targets : List α)
    (chosen : ∀ i y, B i y → good y → win M (key n id t) y →
      ∃ z, B i z ∧ guard z ∧ win M (key n id t) z ∧ t y ≤ t z)
    (avoid : ∀ z, guard z → ∀ x ∈ targets, x = z ∨ p x z → w x ≤ t z) :
    ∃ s, valid p (key n id s) ∧ (∀ z, t z ≤ s z ∧ s z ≤ w z) ∧
      (∀ x ∈ targets, s x = w x) ∧ (∀ z, guard z → s z = t z) ∧
      ∀ x ∈ targets, ¬win M w x →
      terminal B (fun y => good y ∧ win M (key n id t) y) t w x ∨
      exposed B (win M (key n id s)) (key n id s) x := by
  let s := liftTime p w t targets
  have lo (z : α) : t z ≤ s z := (bounds p w t targets z).1
  have hi (z : α) : s z ≤ w z := by
    apply upper _ _ _ _ _ _ (high z)
    intro a _ e
    exact e.elim (fun h => Nat.le_of_eq (congrArg w h)) (fun h => Nat.le_of_lt (actual.2 _ _ h))
  refine ⟨s, legal cap base s (monotone p w t targets tr mono),
    fun z => ⟨lo z, hi z⟩, fun x mem =>
      Nat.le_antisymm (hi x) ((bounds p w t targets x).2 x mem (.inl rfl)),
    fun z gz => Nat.le_antisymm
      (upper p w t targets z _ (Nat.le_refl _) (avoid z gz)) (lo z), ?_⟩
  intro x mem lost
  have raised : s x = w x :=
    Nat.le_antisymm (hi x) ((bounds p w t targets x).2 x mem (.inl rfl))
  by_cases h : terminal B (fun y => good y ∧ win M (key n id t) y) t w x
  · exact .inl h
  right
  constructor
  · intro yes
    apply lost
    apply Rank.smaller (B := fun z => key n id s z < key n id s x) _ yes
    intro z hz
    exact (lt cap s z x).mpr (.inl (by have := hi z; omega))
  · intro i m
    have ex : ∃ y, B i y ∧ good y ∧ win M (key n id t) y ∧ w x < t y := by
      apply Classical.byContradiction
      intro no
      exact h ⟨i,m,fun y r a => Nat.le_of_not_gt (fun v => no ⟨y,r,a.1,a.2,v⟩)⟩
    obtain ⟨y,r,g,a,v⟩ := ex
    obtain ⟨z,bz,gz,wz,l⟩ := chosen i y r g a
    have kept : s z = t z :=
      Nat.le_antisymm (upper p w t targets z _ (Nat.le_refl _) (avoid z gz)) (lo z)
    have pair := simultaneous cap lo hi x z raised kept (Nat.lt_of_lt_of_le v l) lost wz
    exact ⟨z,bz,pair.2.2,pair.1⟩

/-- Either a proxy winner is bad, or every block charging it as
terminal has an empty sample interval up to the last good winner. -/
theorem window {t w : α → Nat} {S B good W : Mask α}
    (pool : ∀ a b, B a → B b → S a → w a ≤ w b → w a ≤ t b)
    (x y : α) (by' : B y) (gy : good y) (wy : W y)
    (last : ∀ z, B z → good z ∧ W z → t z ≤ w x) :
    ∀ a, B a → w x < w a → w a ≤ w y → ¬S a := by
  intro a ba l h sa
  exact Nat.not_lt_of_ge (Nat.le_trans (pool a y ba by' sa h) (last y by' ⟨gy,wy⟩)) l

end LinearMatroid.BlockGuard
