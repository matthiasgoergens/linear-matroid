import Std

/-! Stable longest-path certificates for reports expressed as comparisons.
The edges carry the ID of a report that entails the comparison. -/
namespace LinearMatroid.ExtremaPacking
variable {α : Type}

abbrev Edges (α : Type) := Nat → α → α → Prop

def valid (E : Edges α) (h : α → Nat) :=
  ∀ i x y, E i x y → h x < h y

def tight (E : Edges α) (h : α → Nat) :=
  ∀ y, h y = 0 ∨ ∃ i x, E i x y ∧ h y = h x + 1

/-- Among feasible heights on the finite ground choose one of least sum.
Lowering a positive coordinate must be blocked by an incoming edge. -/
theorem heights (E : Edges α) (xs : List α) (full : ∀ x, x ∈ xs)
    (rank : α → Nat) (ok : valid E rank) :
    ∃ h, valid E h ∧ tight E h := by
  classical
  suffices ∀ n : Nat, ∀ h : α → Nat, valid E h → (xs.map h).sum ≤ n →
      ∃ g, valid E g ∧ tight E g from this _ rank ok (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h good small
    by_cases t : tight E h
    · exact ⟨h,good,t⟩
    unfold tight at t
    obtain ⟨y,hy⟩ := Classical.not_forall.mp t
    let g := fun x => if x = y then h x - 1 else h x
    have le (x) : g x ≤ h x := by unfold g; split <;> omega
    have vg : valid E g := by
      intro i x z e
      have hz := good i x z e
      have hx := le x
      by_cases a : z = y
      · subst z
        have ne : h y ≠ h x + 1 := fun eq => hy (.inr ⟨i,x,e,eq⟩)
        simp only [g,ite_true]
        split <;> omega
      simpa only [g,ite_eq_right_of_eq_false _ _ (eq_false a)] using (show g x < h z by omega)
    have decrease (l : List α) :
        (l.map g).sum ≤ (l.map h).sum ∧
        (y ∈ l → (l.map g).sum < (l.map h).sum) := by
      induction l with
      | nil => simp
      | cons x l hl =>
        have := le x
        have hit (e : y = x) : g x < h x := by
          subst x
          have nz : h y ≠ 0 := fun q => hy (.inl q)
          simp only [g,ite_true]
          omega
        simp only [List.map_cons,List.sum_cons,List.mem_cons]
        grind
    exact ih _ (Nat.lt_of_lt_of_le ((decrease xs).2 (full y)) small)
      g vg (Nat.le_refl _)

theorem least {E : Edges α} {h g : α → Nat} (t : tight E h) (v : valid E g)
    (x : α) : h x ≤ g x := by
  suffices ∀ n y, h y = n → h y ≤ g y from this _ x rfl
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro y eq
    rcases t y with z | ⟨i,b,e,a⟩
    · omega
    have := ih b (by omega)
    have := v i b y e
    omega

def dropReport (E : Edges α) (j : Nat) : Edges α :=
  fun i x y => i ≠ j ∧ E i x y

theorem support (E : Edges α) (h : α → Nat) (t : tight E h)
    (xs : List α) :
    ∃ ids : List Nat, ids.length ≤ xs.length ∧
      (∀ y ∈ xs, h y = 0 → ids.length < xs.length) ∧
      ∀ j, j ∉ ids → ∀ y ∈ xs, h y = 0 ∨
        ∃ i x, dropReport E j i x y ∧ h y = h x + 1 := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨ids,s,src,r⟩ := ih
    rcases t a with z | ⟨i,x,e,eq⟩
    · exact ⟨ids,by simp; omega,by intros; simp; omega,by grind⟩
    refine ⟨i::ids,by simpa,?_,?_⟩
    · intro y hy z
      rcases List.mem_cons.mp hy with rfl | u
      · omega
      simpa using src y u z
    intro j hj y hy
    rcases List.mem_cons.mp hy with rfl | u
    · exact Or.inr ⟨i,x,⟨by grind,e⟩,eq⟩
    exact r j (by grind) y u

theorem source {E : Edges α} {h : α → Nat} (t : tight E h)
    (x : α) : ∃ y, h y = 0 := by
  suffices ∀ n y, h y = n → ∃ z, h z = 0 from this _ x rfl
  intro n
  induction n with
  | zero => exact fun y eq => ⟨y,eq⟩
  | succ n ih =>
    intro y eq
    rcases t y with z | ⟨_,b,_,a⟩
    · exact ⟨y,z⟩
    exact ih b (by omega)

theorem stable (E : Edges α) (h : α → Nat) (v : valid E h) (t : tight E h)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    ∃ ids : List Nat, ids.length ≤ xs.length - 1 ∧
      ∀ j, j ∉ ids → ∀ g, valid (dropReport E j) g → tight (dropReport E j) g → g = h := by
  obtain ⟨ids,s,src,r⟩ := support E h t xs
  refine ⟨ids,?_,?_⟩
  · cases xs with
    | nil => simpa using s
    | cons x xs =>
      obtain ⟨y,z⟩ := source t x
      have := src y (full y) z
      omega
  intro j hj g vg tg
  have vh : valid (dropReport E j) h := fun i x y e => v i x y e.2
  have th : tight (dropReport E j) h := fun y => r j hj y (full y)
  funext y
  exact Nat.le_antisymm (least tg vh y) (least th vg y)

end LinearMatroid.ExtremaPacking
