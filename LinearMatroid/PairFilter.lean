import LinearMatroid.SampleCut

/-! Fix a basis S and an outside element x. If x is spanned by a
prefix ending at y and remains independent even after adding every
other outsider to the preceding prefix, only the comparison to y
is needed. The sample is allowed to be correlated. -/
namespace LinearMatroid.PairFilter
open SampleCut
variable {α : Type}

def outside (S P : Mask α) (x : α) : Mask α :=
  fun z => (z ≠ x ∧ ¬ S z) ∨ P z

theorem threshold (M : Rank α) (S P : Mask α) (x y : α) (t : List α)
    (hx : x ∉ t) (sy : S y)
    (spanned : M.r (add x (add y P)) = M.r (add y P))
    (free : M.r (outside S P x) < M.r (add x (outside S P x)))
    (after : y ∈ t → Sub P (seen S t))
    (before : y ∉ t → Sub (seen S t) P) :
    (y ∈ t → ¬ weak M S x t) ∧ (y ∉ t → strong M S x t) ∧
    (takeItem M allItems x t ↔ y ∉ t) := by
  classical
  have no (hy : y ∈ t) (h : weak M S x t) : False := by
    have sub : Sub (add y P) (seen S t) := by
      rintro z (rfl|a)
      · exact ⟨hy,sy⟩
      exact after hy z a
    have := Rank.smaller sub h
    omega
  have yes (hy : y ∉ t) : strong M S x t := by
    refine Rank.smaller ?_ free
    intro z h
    rcases h with a|a
    · exact .inl a
    by_cases b : S z
    · exact .inr (before hy z ⟨a,b⟩)
    exact .inl ⟨fun e => hx (e ▸ a),b⟩
  exact ⟨no,yes,fun h hy => no hy ((safe M S x t).2 h),
    fun hy => (safe M S x t).1 (yes hy)⟩

end LinearMatroid.PairFilter
