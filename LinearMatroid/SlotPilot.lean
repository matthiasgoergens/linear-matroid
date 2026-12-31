import LinearMatroid.Cover

/-! Canonical cuts of a bipartite eligibility graph. -/
namespace LinearMatroid.SlotPilot
variable {A B : Type} (edge : A → B → Prop)

def slots (X : Mask A) : Mask B := fun b => ∃ a, X a ∧ edge a b
def jobs (Y : Mask B) : Mask A := fun a => ∀ b, edge a b → Y b
def fixed (X : Mask A) (Y : Mask B) := slots edge X = Y ∧ jobs edge Y = X

theorem slotsMono {X X' : Mask A} (h : Sub X X') :
    Sub (slots edge X) (slots edge X') := by
  rintro b ⟨a,e,f⟩
  exact ⟨a,h a e,f⟩

theorem jobsMono {Y Y' : Mask B} (h : Sub Y Y') :
    Sub (jobs edge Y) (jobs edge Y') := by
  intro a m b e
  exact h b (m b e)

theorem expand (X : Mask A) : Sub X (jobs edge (slots edge X)) :=
  fun a h _ e => ⟨a,h,e⟩

theorem normal (X : Mask A) :
    fixed edge (jobs edge (slots edge X)) (slots edge X) := by
  refine ⟨?_,rfl⟩
  funext b
  apply propext
  constructor
  · rintro ⟨a,h,e⟩
    exact h b e
  · exact fun h => slotsMono edge (expand edge X) b h

/-- Between canonical endpoints, shrink the slots and enlarge the jobs
without leaving the interval or raising the cost. -/
theorem interval {L X U : Mask A} {D Y V : Mask B}
    (bot : fixed edge L D) (top : fixed edge U V)
    (lo : Sub L X) (hi : Sub X U) (valid : Sub (slots edge X) Y)
    (cost : Mask A → Mask B → Int)
    (mono : ∀ x y, Sub X x → Sub y Y → cost x y ≤ cost X Y) :
    let x := jobs edge (slots edge X)
    let y := slots edge X
    fixed edge x y ∧ Sub L x ∧ Sub x U ∧ Sub D y ∧ Sub y V ∧
      cost x y ≤ cost X Y := by
  have d : Sub D (slots edge X) := bot.1 ▸ slotsMono edge lo
  have v : Sub (slots edge X) V := top.1 ▸ slotsMono edge hi
  exact ⟨normal edge X, fun i e => expand edge X i (lo i e),
    top.2 ▸ jobsMono edge v, d, v, mono _ _ (expand edge X) valid⟩

/-- The slot trace detects every change of a canonical cut. -/
theorem detect {X U : Mask A} {Y V : Mask B}
    (a : fixed edge X Y) (b : fixed edge U V)
    (change : X ≠ U ∨ Y ≠ V) : Y ≠ V := by
  intro eq
  have : X = U := a.2.symm.trans ((congrArg (jobs edge) eq).trans b.2)
  exact change.elim (fun h => h this) (fun h => h eq)

/-- Contract all new private copies. Their term becomes a constant,
including in the empty-set normalization. -/
theorem cancel (q empty prefixCost : Int) :
    (prefixCost + q) - (empty + q) = prefixCost - empty := by omega

end LinearMatroid.SlotPilot
