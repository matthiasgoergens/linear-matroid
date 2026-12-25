import LinearMatroid.BatchGraph

/-! Independent batches after learning all comparisons across a cut. -/
namespace LinearMatroid.BatchUpdates
open RangeUnion BatchGraph
variable {α : Type} {p r s j : Rel α} {L U : α → Prop}

inductive Walk (j : Rel α) (x : α) : α → Prop
  | nil : Walk j x x
  | step {y z} : Walk j x y → j y z → Walk j x z

def dag (j : Rel α) := ∀ x y, j x y → ¬ Walk j y x
def cut (j : Rel α) (L U : α → Prop) : Rel α :=
  fun x y => j x y ∨ L x ∧ U y

variable {x y z : α}

theorem Walk.trans (h : Walk j x y) (k : Walk j y z) : Walk j x z := by
  induction k with
  | nil => exact h
  | step _ e ih => exact ih.step e

theorem Walk.lift (h : Walk j x y) : Walk (cut j L U) x y := by
  induction h with
  | nil => exact .nil
  | step _ e ih => exact ih.step (.inl e)

theorem shortcut : Walk (cut j L U) x y ↔ Walk j x y ∨
    (∃ l, L l ∧ Walk j x l) ∧ (∃ u, U u ∧ Walk j u y) := by
  constructor
  · intro h
    induction h with
    | nil => exact .inl .nil
    | @step a b _ e ih =>
      rcases e with e | ⟨la,ub⟩
      · rcases ih with w | ⟨left,u,hu,w⟩
        · exact .inl (w.step e)
        · exact .inr ⟨left,u,hu,w.step e⟩
      · refine .inr ⟨?_,b,ub,.nil⟩
        rcases ih with w | h
        · exact ⟨a,la,w⟩
        · exact h.1
  · rintro (w | ⟨⟨l,hl,w⟩,u,hu,v⟩)
    · exact w.lift
    · exact Walk.trans (y := u) (Walk.step w.lift (.inr ⟨hl,hu⟩)) v.lift

theorem cut_dag (h : dag j) : dag (cut j L U) ↔
    ∀ u l, U u → L l → ¬Walk j u l := by
  constructor
  · intro d u l hu hl w
    exact d l u (.inr ⟨hl,hu⟩) w.lift
  · intro safe a b e w
    rcases shortcut.mp w with v | ⟨⟨l,hl,v⟩,u,hu,t⟩
    · rcases e with g | ⟨ha,hb⟩
      · exact h a b g v
      · exact safe b a hb ha v
    · rcases e with g | ⟨ha,hb⟩
      · exact safe u l hu hl ((t.step g).trans v)
      · exact safe u a hu ha t

def targets (s : Rel α) (U : α → Prop) (z : α) :=
  ∃ y, U y ∧ (y = z ∨ s y z)

theorem expand : graph (cut p L U) r s = cut (graph p r s) L (targets s U) := by
  funext a b
  apply propext
  unfold graph cut targets
  constructor
  · rintro ((e | ⟨l,u⟩) | e | ⟨y,(e | ⟨l,u⟩),t⟩)
    · exact .inl (.inl e)
    · exact .inr ⟨l,b,u,.inl rfl⟩
    · exact .inl (.inr (.inl e))
    · exact .inl (.inr (.inr ⟨y,e,t⟩))
    · exact .inr ⟨l,y,u,.inr t⟩
  · rintro ((e | e | ⟨y,e,t⟩) | ⟨l,y,u,(rfl | t)⟩)
    · exact .inl (.inl e)
    · exact .inr (.inl e)
    · exact .inr (.inr ⟨y,.inl e,t⟩)
    · exact .inl (.inr ⟨l,u⟩)
    · exact .inr (.inr ⟨y,.inr ⟨l,u⟩,t⟩)

def conflict (p r s : Rel α) : Rel α :=
  fun a b => ∃ z, (a = z ∨ s a z) ∧ Walk (graph p r s) z b

theorem survives (h : dag (graph p r s)) :
    dag (graph (cut p L U) r s) ↔
    ∀ u l, U u → L l → ¬conflict p r s u l := by
  rw [expand, cut_dag h]
  constructor
  · rintro safe u l hu hl ⟨z,t,w⟩
    exact safe z l ⟨u,hu,t⟩ hl w
  · rintro safe z l ⟨u,hu,t⟩ hl w
    exact safe u l hu hl ⟨z,t,w⟩

theorem update : conflict (cut p L U) r s x y ↔ conflict p r s x y ∨
    (∃ l, L l ∧ conflict p r s x l) ∧ (∃ u, U u ∧ conflict p r s u y) := by
  unfold conflict
  rw [expand]
  constructor
  · rintro ⟨z,t,w⟩
    rcases shortcut.mp w with v | ⟨⟨l,hl,v⟩,b,⟨u,hu,d⟩,q⟩
    · exact .inl ⟨z,t,v⟩
    · exact .inr ⟨⟨l,hl,z,t,v⟩,u,hu,b,d,q⟩
  · rintro (⟨z,t,w⟩ | ⟨⟨l,hl,z,t,v⟩,u,hu,b,d,q⟩)
    · exact ⟨z,t,w.lift⟩
    · exact ⟨z,t,shortcut.mpr (.inr ⟨⟨l,hl,v⟩,b,⟨u,hu,d⟩,q⟩)⟩

end LinearMatroid.BatchUpdates
