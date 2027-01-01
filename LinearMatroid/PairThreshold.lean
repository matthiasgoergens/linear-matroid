import Std

/-! Pair thresholds: recovery after tagging and deterministic events
used in the two sampling bounds. Prices are positions with sentinels. -/
namespace LinearMatroid.PairThreshold
variable {A B T : Type}

def hit (E : A → B → Prop) (a : A → Nat) (p : B → Nat) (t : Nat) (y : B) :=
  p y < t ∧ ∃ x, E x y ∧ a x < t

def candidate (E : A → B → Prop) (a : A → Nat) (p : B → Nat)
    (removed : B → Prop) (q : Nat) (x : A) :=
  a x < q ∧ ∃ y, E x y ∧ ¬removed y ∧ p y < q

/-- Once the sampled positives are removed, any lower bound on
remaining sampled pair scores that is at least t works. -/
theorem recover (E : A → B → Prop) (a : A → Nat) (p : B → Nat)
    (removed : B → Prop) (q t : Nat) (bound : t ≤ q)
    (sound : ∀ y, removed y → hit E a p t y) (y : B) :
    hit E a p t y ↔ removed y ∨
      (p y < t ∧ ∃ x, candidate E a p removed q x ∧ E x y ∧ a x < t) := by
  constructor
  · rintro ⟨hy,x,e,hx⟩
    by_cases r : removed y
    · exact Or.inl r
    · exact Or.inr ⟨hy,x,⟨by omega,y,e,r,by omega⟩,e,hx⟩
  · rintro (r | ⟨hy,x,_,e,hx⟩)
    · exact sound y r
    · exact ⟨hy,x,e,hx⟩

theorem missed (E : A → B → Prop) (a : A → Nat) (p : B → Nat)
    (removed : B → Prop) (pilot : A → Prop) (q : Nat)
    (minimal : ∀ x y, pilot x → E x y → ¬removed y → q ≤ max (a x) (p y))
    (x : A) (h : candidate E a p removed q x) : ¬pilot x := by
  obtain ⟨hx,y,e,r,hy⟩ := h
  intro s
  have := minimal x y s e r
  omega

/-- Each candidate is in the initial segment of the fixed ordering
by cheapest incident pair score for the given removed set. -/
theorem initial (E : A → B → Prop) (a : A → Nat) (p : B → Nat)
    (D : B → Prop) (q : Nat) (x z : A)
    (earlier : ∀ y, E z y → ¬D y → ∃ b, E x b ∧ ¬D b ∧
      max (a x) (p b) ≤ max (a z) (p y))
    (h : candidate E a p D q z) : candidate E a p D q x := by
  obtain ⟨hz,y,e,r,hy⟩ := h
  obtain ⟨b,f,s,le⟩ := earlier y e r
  exact ⟨by omega,b,f,s,by omega⟩

/-- Tags strictly below the actual prices cannot remove a yes witness. -/
theorem filter (E : A → B → Prop) (a : A → Nat) (b p : B → Nat)
    (t : Nat) (safe : ∀ y, p y < b y) :
    (∃ x y, E x y ∧ a x < t ∧ b y < t) ↔
    ∃ y, hit E a p t y ∧ b y < t := by
  constructor
  · rintro ⟨x,y,e,hx,hy⟩
    exact ⟨y,⟨Nat.lt_trans (safe y) hy,x,e,hx⟩,hy⟩
  · rintro ⟨y,⟨_,x,e,hx⟩,hy⟩
    exact ⟨x,y,e,hx,hy⟩

/-- At fixed y, all remaining targets with a cheap neighbour but
dearer y precede the first successful pilot in decreasing order. -/
theorem beforeFirst (price : T → Nat) (tag : Nat) (success : T → Prop)
    (pay : ∀ t, success t → price t ≤ tag)
    (t u : T) (openHit : tag < price t) (stop : success u) :
    price u < price t :=
  Nat.lt_of_le_of_lt (pay u stop) openHit

/-- A per-target permutation tests every unassigned key before the
first witness. Previously assigned keys already have a higher tag. -/
theorem processed (pos : B → Nat) (witness : B → Prop)
    (tag : B → Nat) (price : Nat) (y : B)
    (early : ∀ z, witness z → pos y < pos z)
    (run : price ≤ tag y ∨ ∃ z, witness z ∧ pos z ≤ pos y) :
    price ≤ tag y := by
  rcases run with h|⟨z,w,l⟩
  · exact h
  · exact False.elim (Nat.not_lt_of_ge l (early z w))

end LinearMatroid.PairThreshold
