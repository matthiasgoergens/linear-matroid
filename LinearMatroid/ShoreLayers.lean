import LinearMatroid.FreeShore
import LinearMatroid.SwapQueries

/-! Legality and decision preservation for a layer whose exterior
is placed at the start or end of a simulated order. -/
namespace LinearMatroid.ShoreLayers
open SwapComponents
variable {α : Type} {P : α → α → Prop} {M : Rank α}
  {u v : α → Nat} {W : Mask α}

def stage (part : α → Nat) (p : α → Nat) (n : Nat) (x : α) :=
  part x * n + p x

theorem before {part : α → Nat} {x y : α} {n : Nat} (lt : part x < part y)
    (bound : ∀ a, u a < n) : stage part u n x < stage part u n y := by
  have h := Nat.mul_le_mul_right n lt
  rw [Nat.succ_mul] at h
  have := bound x
  unfold stage
  omega

theorem legal (part : α → Nat) (mono : ∀ a b, P a b → part a ≤ part b)
    (ok : valid P u) {n : Nat} (bound : ∀ a, u a < n) :
    valid P (stage part u n) := by
  constructor
  · intro a b e
    rcases Nat.lt_trichotomy (part a) (part b) with l|h|g
    · exact False.elim ((Nat.ne_of_lt (before l bound)) e)
    · unfold stage at e
      rw [h] at e
      exact ok.1 a b (Nat.add_left_cancel e)
    · exact False.elim ((Nat.ne_of_lt (before g bound)) e.symm)
  · intro a b r
    rcases Nat.eq_or_lt_of_le (mono a b r) with e|lt
    · unfold stage
      rw [e]
      exact Nat.add_lt_add_left (ok.2 a b r) _
    · exact before lt bound

theorem preserved (xs : List α) (ord : order P xs) (full : ∀ z, z ∈ xs)
    (cov : FreeShore.covers M P W)
    (part : α → Nat) (mono : ∀ a b, P a b → part a ≤ part b)
    (ok : valid P u) {n : Nat} (bound : ∀ a, u a < n)
    (x : α) (out : ¬ W x) (inside : ∀ y, W y → part y = part x) :
    win M (stage part u n) x ↔ win M u x := by
  apply sufficient xs ord full (legal part mono ok bound) ok
  intro y e
  unfold stage
  rw [inside y ((cov x y e).resolve_left out)]
  omega

/-- Lifting a square after removing fixed keys. Include all full
predecessors of both available keys and of the remaining prefix. -/
def liftPrefix (P : α → α → Prop) (A : Mask α) (x y : α) : Mask α :=
  fun z => A z ∨ P z x ∨ P z y ∨ ∃ a, A a ∧ P z a

theorem lift (tr : ∀ a b c, P a b → P b c → P a c)
    (A : Mask α) (x y : α) (live : Mask α) (lx : live x) (ly : live y)
    (down : ∀ a b, live a → P a b → A b → A a)
    (pred : ∀ a, live a → (P a x ∨ P a y) → A a)
    (ax : ¬A x) (ay : ¬A y) :
    let S := liftPrefix P A x y
    ideal P S ∧ avail P S x ∧ avail P S y ∧ (∀ a, live a → (S a ↔ A a)) := by
  have same (a : α) (la : live a) : liftPrefix P A x y a ↔ A a := by
    unfold liftPrefix
    grind
  refine ⟨?_,⟨fun h => ax ((same x lx).mp h),fun _ h => Or.inr (Or.inl h)⟩,
    ⟨fun h => ay ((same y ly).mp h),fun _ h => Or.inr (Or.inr (Or.inl h))⟩,same⟩
  intro a b ab h
  rcases h with s|p|q|⟨z,hz,bz⟩
  · exact Or.inr (Or.inr (Or.inr ⟨b,s,ab⟩))
  · exact Or.inr (Or.inl (tr _ _ _ ab p))
  · exact Or.inr (Or.inr (Or.inl (tr _ _ _ ab q)))
  · exact Or.inr (Or.inr (Or.inr ⟨z,hz,tr _ _ _ ab bz⟩))

end LinearMatroid.ShoreLayers
