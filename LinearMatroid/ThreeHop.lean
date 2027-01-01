import Std

namespace LinearMatroid.ThreeHop
variable {α : Type}

/-- F is the bipartite graph of comparisons to avoid, not necessarily
transitively closed. C links opposite extremal witnesses in conflict. -/
def Three (F : α → α → Prop) (x y : α) : Prop :=
  ∃ u v, F x v ∧ F u v ∧ F u y

inductive Odd (C : α → α → Prop) (x : α) : α → Prop
  | edge {y} : C x y → Odd C x y
  | step {v u y} : Odd C x v → C u v → C u y → Odd C x y

structure System (α : Type) where
  F : α → α → Prop
  C : α → α → Prop
  D : α → α → Rat
  a : α → Rat
  b : α → Rat
  price : α → α → Rat
  conflict : ∀ u y, C u y → F u y ∧ b y + D u y < a u
  -- First-shore witnesses are points of contact with the upper envelope.
  contact : ∀ x v u y, C x v → C u y → a u ≤ a x + D x y + D u y
  margin : ∀ x y, Three F x y → ¬F x y →
    a x + price x y ≤ b y + D x y
  buffer : ∀ x y, Three F x y → 2 * D x y ≤ price x y

variable (s : System α)

theorem starts {C : α → α → Prop} {x y : α} (h : Odd C x y) :
    ∃ v, C x v := by
  induction h with
  | edge e => exact ⟨_, e⟩
  | step _ _ _ ih => exact ih

/-- All opposite witnesses in the same component are adjacent in F. -/
theorem shortcut {x y : α} (h : Odd s.C x y) : s.F x y := by
  induction h with
  | edge e => exact (s.conflict _ _ e).1
  | @step v u y prev e f ih =>
    obtain ⟨z, hz⟩ := starts prev
    have hp : Three s.F x y := ⟨u,v,ih,(s.conflict _ _ e).1,(s.conflict _ _ f).1⟩
    have hc := s.contact x z u y hz f
    have he := (s.conflict _ _ f).2
    have hm := s.margin x y hp
    have hb := s.buffer x y hp
    grind

/-- Marked labels need not themselves be extremal witnesses. -/
theorem marked {x y u v : α} (hx : s.F x v) (hy : s.F u y)
    (path : Odd s.C u v) (p q : Rat) (yes : p ≤ s.a x) (no : s.b y < q)
    (tilt : q - p + s.D x y ≤ s.price x y) : s.F x y := by
  have hp : Three s.F x y := ⟨u,v,hx,shortcut s path,hy⟩
  have hm := s.margin x y hp
  grind

/-- Uniform degree bound. The two outer positions together charge
at most two endpoints of a split edge, the middle at most degree. -/
theorem congestion (outer middle degree cuts n : Nat)
    (ho : outer ≤ 2 * cuts) (hm : middle ≤ degree * cuts)
    (split : n ≤ outer + middle) : n ≤ (degree + 2) * cuts := by
  rw [Nat.add_mul]
  omega

end LinearMatroid.ThreeHop
