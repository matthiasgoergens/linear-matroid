import LinearMatroid.SwapLink

/-! Redirect an arbitrary loss certificate to incident comparisons. -/
namespace LinearMatroid.Redirect
open SwapComponents SwapLink
variable {α : Type} {M : Rank α} {p q : α → α → Prop} {x : α} {L : Mask α}

/-- The comparison y < x implies everything in the old downset of y. -/
def cover (p : α → α → Prop) (x : α) (U : Mask α) : Mask α :=
  fun v => p v x ∨ ∃ y, U y ∧ (v = y ∨ p v y)

/-- Keep the left endpoints of comparisons ending no later than x. -/
def tails (q : α → α → Prop) (L : Mask α) (x : α) : Mask α :=
  fun u => ∃ v, q u v ∧ add x L v

def cert (M : Rank α) (p q : α → α → Prop) (x : α) :=
  ∀ D, ideal p D → avail p D x → ideal q D → avail q D x → ¬ wins M x D

theorem incident (i : ideal p L) (a : avail p L x) {U : Mask α} (s : Sub U L) :
    Sub (cover p x U) L := by
  intro v h
  rcases h with e|⟨y,t,rfl|e⟩
  · exact a.2 v e
  · exact s v t
  · exact i v y e (s y t)

/-- q need not be transitively closed. -/
theorem redirect (tr : ∀ a b c, p a b → p b c → p a c)
    (i : ideal p L) (a : avail p L x) (j : ideal q L) (b : avail q L x)
    (c : cert M p q x) : ¬wins M x (cover p x (tails q L x)) := by
  have s : Sub (tails q L x) L := by
    rintro u ⟨v,e,rfl|h⟩
    · exact b.2 u e
    · exact j u v e h
  have d := incident i a s
  refine c _ ?_ ⟨fun v => a.1 (d x v),fun t h => .inl h⟩ ?_
    ⟨fun v => a.1 (d x v),fun t h => .inr ⟨t,⟨x,h,.inl rfl⟩,.inl rfl⟩⟩
  · intro u v e h
    rcases h with g | ⟨y,t,rfl|g⟩
    · exact .inl (tr u v x e g)
    · exact .inr ⟨v,t,.inr e⟩
    · exact .inr ⟨y,t,.inr (tr u v y e g)⟩
  · exact fun u v e h => .inr ⟨u,⟨v,e,.inr (d v h)⟩,.inl rfl⟩

theorem sound (i : ideal p L) (a : avail p L x) {U : Mask α} (s : Sub U L)
    (span : ¬wins M x (cover p x U)) : ¬wins M x L :=
  fun w => span (Rank.smaller (incident i a s) w)

/-- The left endpoint of any useful single comparison is in the
precomputed set of possible cheaper partners. -/
theorem single (tr : ∀ a b c, p a b → p b c → p a c)
    (i : ideal p L) (a : avail p L x) (j : ideal q L) (b : avail q L x)
    (c : cert M p q x) (live : wins M x (fun t => p t x))
    (u : α) (one : ∀ y z, q y z → y = u) :
    L u ∧ ¬wins M x (cover p x (fun t => t = u)) := by
  have r := redirect tr i a j b c
  have s : Sub (tails q L x) (fun t => t = u) := by
    rintro y ⟨v,h,_⟩; exact one y v h
  constructor
  · apply Classical.byContradiction
    intro no
    refine r (Rank.smaller ?_ live)
    rintro t (e|⟨y,h,_⟩)
    · exact e
    obtain ⟨v,g,k⟩ := h
    have e := one y v g
    exact (no (e ▸ k.elim (fun f => b.2 y (f ▸ g)) (j y v g))).elim
  · intro w
    refine r (Rank.smaller ?_ w)
    rintro t (e|⟨y,h,k⟩)
    · exact .inl e
    · exact .inr ⟨y,s y h,k⟩

end LinearMatroid.Redirect
