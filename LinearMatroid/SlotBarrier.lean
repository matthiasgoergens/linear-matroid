import LinearMatroid.TwoSlots

namespace LinearMatroid.SlotBarrier

/-- Each dense block from i to j costs at least the smaller of the
two counts across a directed cut. -/
def Paid {ι : Type} (edge : ι → ι → Prop) (l r : ι → Nat) (c : Nat) :=
  ∀ i j, edge i j → min (l i) (r j) ≤ c

inductive Walk {ι : Type} (edge : ι → ι → Prop) : ι → ι → Prop
  | nil (i) : Walk edge i i
  | step {i j k} : Walk edge i j → edge j k → Walk edge i k

variable {ι : Type} {edge : ι → ι → Prop} {l r : ι → Nat} {c : Nat}

theorem propagate (bill : Paid edge l r c) (big : ∀ i, 2*c < l i + r i)
    {i j} (start : c < l i) (path : Walk edge i j) : c < l j := by
  induction path with
  | nil => exact start
  | @step j k _ e ih =>
    have := bill j k e
    have := big k
    omega

theorem side (bill : Paid edge l r c) (big : ∀ i, 2*c < l i + r i)
    (paths : ∀ i j, Walk edge i j) (incoming : ∀ j, ∃ i, edge i j) :
    (∀ i, l i ≤ c) ∨ (∀ i, r i ≤ c) := by
  by_cases h : ∀ i, l i ≤ c
  · exact .inl h
  · simp only [Classical.not_forall, Nat.not_le] at h
    obtain ⟨i,hi⟩ := h
    right
    intro j
    obtain ⟨k,e⟩ := incoming j
    have := bill k j e
    have := propagate bill big hi (paths i k)
    omega

inductive Tree (edge : ι → ι → Prop) : (ι → Nat) → Nat → ((ι → Nat) → Prop) → Prop
  | leaf (s) (ok : (ι → Nat) → Prop) (h : ok s) : Tree edge s 0 ok
  | node {l r : ι → Nat} {c p q ok} (bill : Paid edge l r c)
      (left : Tree edge l p ok) (right : Tree edge r q ok) :
      Tree edge (fun i => l i + r i) (p+q+c) ok

theorem large (paths : ∀ i j, Walk edge i j) (incoming : ∀ j, ∃ i, edge i j)
    {s p ok} (tree : Tree edge s p ok) (big : ∀ i, 2*p < s i) :
    ∃ t, ok t ∧ ∀ i, s i ≤ t i + p := by
  induction tree with
  | leaf s ok h => exact ⟨s, h, fun _ => Nat.le_refl _⟩
  | @node l r c p q ok bill _ _ il ir =>
    change ∀ i, 2*(p+q+c) < l i + r i at big
    rcases side bill (fun i => by have := big i; omega) paths incoming with h|h
    · obtain ⟨t,ht,dt⟩ := ir (fun i => by have := big i; have := h i; omega)
      exact ⟨t,ht,fun i => by have := dt i; have := h i; dsimp; omega⟩
    · obtain ⟨t,ht,dt⟩ := il (fun i => by have := big i; have := h i; omega)
      exact ⟨t,ht,fun i => by have := dt i; have := h i; dsimp; omega⟩

/-- A complete crossed pattern forces an entire group out of an
avoiding rectangle, regardless of how the labels are interleaved. -/
theorem emptyGroup {α β γ : Type} (p : TwoSlots.Slots α β γ)
    (A B U V : α → Prop) (avoid : ∀ x y, (A x ∨ B x) → (U y ∨ V y) →
      ¬ TwoSlots.allowed p x y)
    (forced : ∀ a b u v, A a → B b → U u → V v →
      TwoSlots.allowed p a u ∨ TwoSlots.allowed p b v) :
    (¬ ∃ a, A a) ∨ (¬ ∃ b, B b) ∨ (¬ ∃ u, U u) ∨ (¬ ∃ v, V v) := by
  by_cases ha : ∃ a, A a
  · obtain ⟨a,ha⟩ := ha
    by_cases hb : ∃ b, B b
    · obtain ⟨b,hb⟩ := hb
      by_cases hu : ∃ u, U u
      · obtain ⟨u,hu⟩ := hu
        right; right; right
        rintro ⟨v,hv⟩
        exact (forced a b u v ha hb hu hv).elim
          (avoid a u (.inl ha) (.inl hu)) (avoid b v (.inr hb) (.inr hv))
      · exact .inr (.inr (.inl hu))
    · exact .inr (.inl hb)
  · exact .inl ha

end LinearMatroid.SlotBarrier
