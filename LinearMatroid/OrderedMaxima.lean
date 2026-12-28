import Std

/-! Ordered set maxima and induced matchings under internal refinements. -/
namespace LinearMatroid.OrderedMaxima
variable {α β γ δ : Type}

def Private (E : α → β → Prop) (B : α → Prop) (x : α) :=
  ∃ y, E x y ∧ ∀ z, B z → E z y → z = x

/-- V includes x. Zero stands for an empty previous column. -/
structure Threshold (E : α → β → Prop) (w : α → Nat)
    (V : α → Prop) (x : α) (h : Nat) : Prop where
  upper : ∃ y, E x y ∧ ∀ z, V z → z ≠ x → E z y → w z ≤ h
  lower : ∀ y, E x y → h = 0 ∨ ∃ z, V z ∧ z ≠ x ∧ E z y ∧ h ≤ w z

variable {E : α → β → Prop} {w : α → Nat} {V : α → Prop} {x : α} {h : Nat}

theorem insert (q : Threshold E w V x h) (pos : 0 < w x) :
    h < w x ↔ ∃ y, E x y ∧ ∀ z, V z → z ≠ x → E z y → w z < w x := by
  constructor
  · intro lt
    obtain ⟨y,e,u⟩ := q.upper
    exact ⟨y,e,fun z v n f => Nat.lt_of_le_of_lt (u z v n f) lt⟩
  · rintro ⟨y,e,u⟩
    rcases q.lower y e with a|⟨z,v,n,f,l⟩
    · omega
    exact Nat.lt_of_le_of_lt l (u z v n f)

/-- Skipping a record below the whole block forces privacy in it. -/
theorem far (q : Threshold E w V x h) (B : α → Prop)
    (sub : ∀ z, B z → V z) (u : α) (skip : h < w u)
    (below : ∀ z, B z → w u < w z) : Private E B x := by
  obtain ⟨y,e,t⟩ := q.upper
  refine ⟨y,e,fun z b f => ?_⟩
  apply Classical.byContradiction
  intro n
  have := t z (sub z b) n f
  have := below z b
  omega

def Width (E : α → β → Prop) (k : Nat) :=
  ∀ (n : Nat) (a : Fin n → α) (b : Fin n → β),
    (∀ i j, E (a i) (b j) ↔ i = j) → n ≤ k

theorem count {n k : Nat} (bound : Width E k) (B : α → Prop)
    (a : Fin n → α) (distinct : ∀ i j, a i = a j → i = j)
    (inB : ∀ i, B (a i)) (priv : ∀ i, Private E B (a i)) : n ≤ k := by
  let b := fun i => Classical.choose (priv i)
  have f (i : Fin n) := Classical.choose_spec (priv i)
  apply bound n a b
  intro i j
  exact ⟨fun e => distinct i j ((f j).2 _ (inB i) e),fun eq => eq ▸ (f j).1⟩

theorem pullback {k : Nat} (bound : Width E k)
    (L : γ → α → Prop) (R : β → δ → Prop) (Q : γ → δ → Prop)
    (factor : ∀ x y, Q x y ↔ ∃ a b, L x a ∧ E a b ∧ R b y) :
    Width Q k := by
  intro n c d diag
  have witness (i : Fin n) := (factor _ _).mp ((diag i i).mpr rfl)
  let a := fun i => Classical.choose (witness i)
  have edge (i : Fin n) := Classical.choose_spec (witness i)
  let b := fun i => Classical.choose (edge i)
  have path (i : Fin n) := Classical.choose_spec (edge i)
  apply bound n a b
  intro i j
  constructor
  · intro e
    exact (diag i j).mp ((factor _ _).mpr ⟨a i,b j,(path i).1,e,(path j).2.2⟩)
  · rintro rfl
    exact (path i).2.1

end LinearMatroid.OrderedMaxima
