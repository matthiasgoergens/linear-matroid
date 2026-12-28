import LinearMatroid.TreeSlots

/-! Deterministic score inequalities for TREE_REPLAY.md. A layout may
have absent labels, so we specify the active leaves separately. -/
namespace LinearMatroid.TreeReplay
open TreeSlots
variable {V : Type} {T U : Layout V} {A B : Cut V} {k a b : Nat}
  {p q r : V → Nat}

def Bound (T : Layout V) (A : Cut V) (k : Nat) (p q : V → Nat) (a : Nat) :=
  ∀ E : V → V → Prop, width T E k →
    (∀ x y, E x y → A x ∧ A y ∧ p x < p y) →
    ∃ z : List V, z.length ≤ a ∧
      ∀ x y, E x y → x ∉ z → y ∉ z → q x < q y

/-- Restrict requests to surviving vertices and transport to another
layout whose nontrivial cuts there already occur in the first. -/
theorem transport {E : V → V → Prop} (h : width T E k) (L : Cut V)
    (cuts : ∀ c, U.use c → ∀ x y, L x → L y → crosses c x y →
      ∃ d, T.use d ∧ ∀ z, L z → (d z ↔ c z)) :
    width U (fun x y => E x y ∧ L x ∧ L y) k := by
  intro c hc x y hs
  obtain ⟨d, hd, eq⟩ := cuts c hc _ _ (hs 0).2.2.1 (hs 0).2.2.2 (hs 0).1
  obtain ⟨i,j,ij,e⟩ := h d hd x y (fun i =>
    ⟨⟨(eq _ (hs i).2.2.1).mpr (hs i).1.1,
      fun hy => (hs i).1.2 ((eq _ (hs i).2.2.2).mp hy)⟩, (hs i).2.1⟩)
  exact ⟨i,j,ij,e,(hs j).2.2.1,(hs i).2.2.2⟩

theorem triangle (h : Bound T A k p q a) (g : Bound T A k q r b) :
    Bound T A k p r (a+b) := by
  intro E w ok
  obtain ⟨z,hz,f⟩ := h E w ok
  have w' := transport (U := T) w (fun x => x ∉ z)
    (fun c hc _ _ _ _ _ => ⟨c,hc,fun _ _ => Iff.rfl⟩)
  obtain ⟨s,hs,l⟩ := g _ w' (fun x y e =>
    ⟨(ok x y e.1).1,(ok x y e.1).2.1,f x y e.1 e.2.1 e.2.2⟩)
  refine ⟨z ++ s, by rw [List.length_append]; omega, ?_⟩
  intro x y e hx hy
  simp only [List.mem_append, not_or] at hx hy
  exact l x y ⟨e,hx.1,hy.1⟩ hx.2 hy.2

/-- Changing the placement or presence of labels in z increases
the score by at most the length of z. Apply in both directions. -/
theorem change (h : Bound U B k p q a) (z : List V)
    (incl : ∀ x, A x → x ∉ z → B x)
    (cuts : ∀ c, U.use c → ∀ x y, (A x ∧ x ∉ z) → (A y ∧ y ∉ z) →
      crosses c x y → ∃ d, T.use d ∧ ∀ u, (A u ∧ u ∉ z) → (d u ↔ c u)) :
    Bound T A k p q (a+z.length) := by
  intro E w ok
  have w' := transport w (fun x => A x ∧ x ∉ z) cuts
  obtain ⟨s,hs,l⟩ := h _ w' (fun x y e =>
    ⟨incl x e.2.1.1 e.2.1.2,incl y e.2.2.1 e.2.2.2,(ok x y e.1).2.2⟩)
  refine ⟨s ++ z, by rw [List.length_append]; omega, ?_⟩
  intro x y e hx hy
  simp only [List.mem_append, not_or] at hx hy
  exact l x y ⟨e,⟨(ok x y e).1,hx.2⟩,(ok x y e).2.1,hy.2⟩ hx.1 hy.1

end LinearMatroid.TreeReplay
