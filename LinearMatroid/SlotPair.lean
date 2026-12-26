import Std

/-! Combining two optimisers by separation in a common exchange graph. -/
namespace LinearMatroid.SlotPair
variable {B I J : Type}

def meets (f : B → I → Nat) (need : I → Nat) (x : B) :=
  ∀ i, need i ≤ f x i

theorem trapped {f : B → I → Nat} {g : B → J → Nat}
    {a : I → Nat} {b : J → Nat} {better : B → B → Prop}
    {step : B → B → Prop} {best x : B}
    (mixed : ∀ u i j, a i + b j ≤ f u i + g u j)
    (lip : ∀ u v, step u v → ∀ i, f u i ≤ f v i + 1)
    (improve : ∀ u, u ≠ best → ∃ v, step u v ∧ better v u)
    (opt : ∀ v, meets f a v → ¬ better v x)
    (miss : ¬ meets g b x) : x = best := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨v, adj, lt⟩ := improve x ne
  apply opt v _ lt
  intro i
  apply Classical.byContradiction
  intro bad
  apply miss
  intro j
  have := mixed x i j
  have := lip x v adj i
  omega

theorem combine {f : B → I → Nat} {g : B → J → Nat}
    {a : I → Nat} {b : J → Nat} {better : B → B → Prop}
    {step : B → B → Prop} {best x y : B}
    (mixed : ∀ u i j, a i + b j ≤ f u i + g u j)
    (lf : ∀ u v, step u v → ∀ i, f u i ≤ f v i + 1)
    (lg : ∀ u v, step u v → ∀ j, g u j ≤ g v j + 1)
    (improve : ∀ u, u ≠ best → ∃ v, step u v ∧ better v u)
    (hx : meets f a x) (hy : meets g b y)
    (ox : ∀ v, meets f a v → ¬ better v x)
    (oy : ∀ v, meets g b v → ¬ better v y) :
    (meets f a x ∧ meets g b x) ∨ (meets f a y ∧ meets g b y) := by
  by_cases h : meets g b x
  · exact Or.inl ⟨hx,h⟩
  refine Or.inr ⟨?_,hy⟩
  apply Classical.byContradiction
  intro k
  have e := trapped mixed lf improve ox h
  have d := trapped (g := f) (a := b) (b := a)
    (fun u j i => by have := mixed u i j; omega) lg improve oy k
  exact k ((d.trans e.symm) ▸ hx)
end LinearMatroid.SlotPair
