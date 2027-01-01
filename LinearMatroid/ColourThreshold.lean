import Std

/-! Removing one arbitrary coordinate from a coloured threshold query. -/
namespace LinearMatroid.ColourThreshold
variable {A C : Type}

structure Row (A C : Type) where
  colour : C
  key : A
  tag : Nat
  tail : List Nat

def tailOK (t : Nat) (r : Row A C) :=
  r.tag < t ∧ ∀ y ∈ r.tail, y < t

def valid (a : A → Nat) (t : Nat) (r : Row A C) :=
  a r.key < t ∧ tailOK t r

def colours (E : Row A C → Prop) (a : A → Nat) (t : Nat) (c : C) :=
  ∃ r, E r ∧ r.colour = c ∧ valid a t r

def found (E : Row A C → Prop) (a : A → Nat) (t : Nat) (S : A → Prop) (c : C) :=
  ∃ r, E r ∧ r.colour = c ∧ S r.key ∧ max r.tag (a r.key) < t ∧
    ∀ y ∈ r.tail, y < t

def participant (E : Row A C → Prop) (a : A → Nat) (t : Nat) (S : A → Prop) (x : A) :=
  ∃ r, E r ∧ r.key = x ∧ ¬found E a t S r.colour ∧ valid a t r

theorem recover (E : Row A C → Prop) (a : A → Nat) (t : Nat)
    (S : A → Prop) (c : C) :
    colours E a t c ↔ found E a t S c ∨
      ∃ r, E r ∧ r.colour = c ∧ participant E a t S r.key ∧ tailOK t r := by
  constructor
  · rintro ⟨r,e,h,w⟩
    by_cases f : found E a t S c
    · exact .inl f
    · exact .inr ⟨r,e,h,⟨r,e,rfl,by rwa [h],w⟩,w.2⟩
  · rintro (⟨r,e,h,_,u,d⟩ | ⟨r,e,h,⟨s,_,eq,_,v⟩,u⟩)
    · exact ⟨r,e,h,by omega,by omega,d⟩
    · exact ⟨r,e,h,eq ▸ v.1,u⟩

/-- A colour that remains active had every one of its true
first-coordinate witnesses missed by the sample. -/
theorem missAll (E : Row A C → Prop) (a : A → Nat) (t : Nat)
    (S : A → Prop) (r : Row A C) (e : E r) (w : valid a t r)
    (no : ¬found E a t S r.colour) : ¬S r.key := by
  intro s
  exact no ⟨r,e,rfl,s,by have := w.2.1; have := w.1; omega,w.2.2⟩

theorem filter (a p : A → Nat) (t : Nat) (r : Row A C)
    (bound : p r.key ≤ a r.key) :
    valid a t r ↔ a r.key < t ∧ max r.tag (p r.key) < t ∧
      ∀ y ∈ r.tail, y < t := by
  unfold valid tailOK
  grind

/-- At an unreported target a false candidate requires that no
earlier sampled compatible threshold between t and the key intervened. -/
theorem noPilot (a p : A → Nat) (t u : Nat) (r : Row A C)
    (hit : max r.tag (p r.key) < t) (before : t < u)
    (safe : u ≤ a r.key) (paid : u ≤ a r.key → u ≤ p r.key) : False := by
  have := paid safe
  omega

/-- Failure of a coordinate persists as the sampled thresholds decrease. -/
theorem discard (t u z : Nat) (rest : u ≤ t) (fail : t ≤ z) :
    ¬z < u := by omega

end LinearMatroid.ColourThreshold
