import LinearMatroid.SwapComponents

/-! The equal-marginal test for a possible exchange component. -/
namespace LinearMatroid.Frontier
open SwapComponents
variable {α : Type} {M : Rank α} {p : α → α → Prop} {C : Mask α}

def equal (M : Rank α) (p : α → α → Prop) (C : Mask α) :=
  ∀ A, ideal p A → ∀ x y, avail p A x → avail p A y →
    C x → C y → M.r (add x A) = M.r (add y A)

/-- A losing predecessor and a later winner with equal frontier
marginals must be ordered by the partial order. -/
theorem ordered (h : equal M p C) (trans : ∀ a b c, p a b → p b c → p a c)
    (irr : ∀ a, ¬ p a a) (A B : Mask α) (sub : Sub A B) (i : ideal p A)
    (x y : α) (ax : avail p A x) (by' : avail p B y) (cx : C x) (cy : C y)
    (lose : M.r (add x A) = M.r A) (win : M.r B < M.r (add y B)) : p x y := by
  apply Classical.byContradiction
  intro notxy
  let D : Mask α := fun z => A z ∨ p z y
  have d : ideal p D := by
    intro a b ab hb
    exact hb.elim (fun u => Or.inl (i a b ab u)) (fun u => Or.inr (trans a b y ab u))
  have dx : avail p D x :=
    ⟨fun hx => hx.elim ax.1 notxy,fun a u => Or.inl (ax.2 a u)⟩
  have dy : avail p D y :=
    ⟨fun hy => hy.elim (fun u => by'.1 (sub y u)) (irr y),fun a u => Or.inr u⟩
  have w := Rank.smaller (A := D) (fun z hz => hz.elim (sub z) (by'.2 z)) win
  rw [← h D d x y dx dy cx cy] at w
  have a := Rank.smaller (A := A) (fun _ hz => Or.inl hz) w
  omega

/-- Any legal swap within the class gives either two equal
decisions or 10. With one endpoint outside a closed class the
decision of the insider does not depend on which comes first. -/
theorem square (h : equal M p C) (cl : closed M p C) (A : Mask α) (i : ideal p A)
    (x y : α) (ne : x ≠ y) (ax : avail p A x) (ay : avail p A y) (cx : C x) :
    (C y → M.r (add x A) = M.r (add y A) ∧
       M.r (add y (add x A)) - M.r (add x A) ≤ M.r (add x A) - M.r A) ∧
    (¬ C y → M.r (add x (add y A)) - M.r (add y A) = M.r (add x A) - M.r A) := by
  have sub := M.diminish x A (add y A) (fun _ a => Or.inr a)
  constructor
  · intro cy
    have e := h A i x y ax ay cx cy
    have comm : add y (add x A) = add x (add y A) := by
      funext z; simp [add,or_left_comm]
    rw [comm]
    exact ⟨e, by omega⟩
  · intro cy
    have rev : M.r (add x A) + M.r (add y A) ≤ M.r A + M.r (add x (add y A)) :=
      Nat.le_of_not_gt (fun z => cy ((cl x y ⟨ne,A,i,ax,ay,z⟩).mp cx))
    omega

/-- An exchange across two distinct signatures in a minimum of
modular counts needs one term containing both and one missing both. -/
theorem witnesses {ι : Type} (cost u v : ι → Nat) (r : Nat)
    (unitU : ∀ i, u i ≤ 1) (unitV : ∀ i, v i ≤ 1)
    (lower : ∀ i, r ≤ cost i)
    (x : ∀ i, r+1 ≤ cost i + u i) (y : ∀ i, r+1 ≤ cost i + v i)
    (base : ∃ i, cost i = r) (pair : ∃ i, cost i + u i + v i = r+1) :
    (∃ i, u i = 1 ∧ v i = 1) ∧ (∃ j, u j = 0 ∧ v j = 0 ∧ cost j = r+1) := by
  obtain ⟨i,hi⟩ := base
  obtain ⟨j,hj⟩ := pair
  have := unitU i
  have := unitV i
  have := lower j
  have := x i
  have := y i
  have := x j
  have := y j
  exact ⟨⟨i, by omega, by omega⟩, ⟨j, by omega, by omega, by omega⟩⟩

end LinearMatroid.Frontier
