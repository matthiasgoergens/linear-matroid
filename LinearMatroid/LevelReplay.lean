import LinearMatroid.TreeReplay

/-! Rectangles and reconstruction in LEVEL_REPLAY.md. -/
namespace LinearMatroid.LevelReplay
open TreeSlots TreeReplay
variable {V : Type}

/-- A directed cut has a rectangle of crossing requests whenever
all used sources have index below all used targets. -/
theorem widthOne {T : Layout V} (parent child : V → Nat)
    (rect : ∀ c, T.use c → ∀ x y u v,
      crosses c x y → crosses c u v →
      parent x = parent y → child x < child y →
      parent u = parent v → child u < child v →
      parent u = parent y ∧ child u < child y) :
    width T (fun x y => parent x = parent y ∧ child x < child y) 1 := by
  intro c hc x y h
  exact ⟨0,1,by decide,rect c hc _ _ _ _ (h 0).1 (h 1).1
    (h 0).2.1 (h 0).2.2 (h 1).2.1 (h 1).2.2⟩

/-- If the child numbers in a subtree form a convex interval,
an outside target later than one inside source is later than all. -/
theorem interval {a b i j u : Nat}
    (ia : a ≤ i) (ub : u ≤ b) (ij : i < j) (out : ¬(a ≤ j ∧ j ≤ b)) :
    u < j := by omega

/-- A fixed coordinate of the undeleted children is already in
true order under the proposed output. -/
theorem surviving {T : Layout V} {p q parent child : V → Nat} {d : Nat}
    (score : Bound T (fun _ => True) 1 p q d)
    (w : width T (fun x y => parent x = parent y ∧ child x < child y) 1)
    (trueOrder : ∀ x y, parent x = parent y → child x < child y → p x < p y) :
    ∃ z : List V, z.length ≤ d ∧ ∀ x y, parent x = parent y →
      child x < child y → x ∉ z → y ∉ z → q x < q y := by
  obtain ⟨z,hz,ok⟩ := score _ w (fun x y h => ⟨trivial,trivial,trueOrder x y h.1 h.2⟩)
  exact ⟨z,hz,fun x y a b => ok x y ⟨a,b⟩⟩

/-- The ranks of missing children plus the order of the others
fix the whole permutation. Each new position is either prescribed
or belongs to the least remaining unprescribed child. -/
theorem decode {C : Type} (r s q : C → Nat) (bad : C → Prop)
    (fullR : ∀ i x, r x = i → ∃ y, s y = i)
    (fullS : ∀ i y, s y = i → ∃ x, r x = i)
    (injR : ∀ x y, r x = r y → x = y) (injS : ∀ x y, s x = s y → x = y)
    (agree : ∀ x, bad x → r x = s x)
    (ordR : ∀ x y, ¬bad x → ¬bad y → r x < r y → q x < q y)
    (ordS : ∀ x y, ¬bad x → ¬bad y → s x < s y → q x < q y) :
    ∀ x, r x = s x := by
  suffices h : ∀ i x y, r x = i → s y = i → x = y by
    intro x
    obtain ⟨y,hy⟩ := fullR _ x rfl
    have eq := h _ x y rfl hy
    subst y
    exact hy.symm
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro x y hx hy
    by_cases eq : x = y
    · exact eq
    have nx : ¬bad x := fun b => eq (injS _ _ ((agree x b).symm.trans (hx.trans hy.symm)))
    have ny : ¬bad y := fun b => eq (injR _ _ (hx.trans (hy.symm.trans (agree y b).symm)))
    have ry : i < r y := by
      apply Classical.byContradiction
      intro h
      have lt : r y < i := by
        have : r x ≠ r y := fun e => eq (injR _ _ e)
        omega
      obtain ⟨z,hz⟩ := fullR _ y rfl
      have := ih _ lt y z rfl hz
      subst z
      omega
    have sx : i < s x := by
      apply Classical.byContradiction
      intro h
      have lt : s x < i := by
        have : s x ≠ s y := fun e => eq (injS _ _ e)
        omega
      obtain ⟨z,hz⟩ := fullS _ x rfl
      have := ih _ lt z x hz rfl
      subst z
      omega
    have := ordR x y nx ny (by omega)
    have := ordS y x ny nx (by omega)
    omega

end LinearMatroid.LevelReplay
