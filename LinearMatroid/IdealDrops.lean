import Std

/-! Slack on a lattice of ideals. The integer version also covers
rational inputs after clearing a common denominator. -/
namespace LinearMatroid.IdealDrops
variable {α : Type}
abbrev SetOf (α : Type) := α → Prop
def sub (A B : SetOf α) := ∀ x, A x → B x
def meet (A B : SetOf α) := fun x => A x ∧ B x
def join (A B : SetOf α) := fun x => A x ∨ B x

structure Slack (α : Type) where
  legal : SetOf α → Prop
  cost : SetOf α → Int
  cap : ∀ {A B}, legal A → legal B → legal (meet A B)
  cup : ∀ {A B}, legal A → legal B → legal (join A B)
  nonneg : ∀ {A}, legal A → 0 ≤ cost A
  sm : ∀ {A B}, legal A → legal B →
    cost (meet A B) + cost (join A B) ≤ cost A + cost B

variable (s : Slack α)

/-- Intersection and union of optimal lifts again minimise. -/
theorem uncross {A B : SetOf α} {i j : Int}
    (a : s.legal A) (b : s.legal B) (ha : s.cost A = i) (hb : s.cost B = j)
    (lo : i ≤ s.cost (meet A B)) (hi : j ≤ s.cost (join A B)) :
    s.cost (meet A B) = i ∧ s.cost (join A B) = j := by
  have := s.sm a b
  omega

/-- A greatest lift of a larger ideal contains every smaller optimum. -/
theorem nested {A B : SetOf α} (a : s.legal A) (b : s.legal B)
    (lo : s.cost A ≤ s.cost (meet A B)) (hi : s.cost B ≤ s.cost (join A B))
    (greatest : s.cost (join A B) = s.cost B → sub (join A B) B) : sub A B := by
  have h := greatest (uncross s a b rfl rfl lo hi).2
  exact fun x hx => h x (Or.inl hx)

/-- Z is a tight witness containing the part of I outside A
and missing every element of A outside I. -/
theorem split {A I Z : SetOf α} (a : s.legal A) (i : s.legal I) (z : s.legal Z)
    (ha : s.cost A = 0) (hz : s.cost Z = 0)
    (covers : sub I (join A Z)) (avoids : sub (meet A Z) I) :
    s.cost I = s.cost (meet I A) + s.cost (join I A) := by
  have p := s.sm i a
  have q := s.sm (s.cap i a) z
  have r := s.sm (s.cup i a) (s.cup (s.cap i a) z)
  have eq : meet (join I A) (join (meet I A) Z) = I := by
    funext x
    specialize covers x
    specialize avoids x
    unfold join meet at *
    grind
  rw [eq] at r
  have h := s.nonneg (s.cap (s.cap i a) z)
  have g := s.nonneg (s.cup (s.cup i a) (s.cup (s.cap i a) z))
  omega

/-- A new reference preserves a tight block when its prefix
through the trigger contains only unrelated extras. -/
theorem replace {A C Z : SetOf α} (ac : s.legal (join A C)) (z : s.legal Z)
    (hz : s.cost Z = 0) (eq : meet (join A C) Z = C)
    {a' c' : Int} (a : 0 ≤ a') (c : 0 ≤ c')
    (shift : a' + c' = s.cost C - s.cost (join A C)) :
    a' = 0 ∧ c' = 0 := by
  have h := s.sm ac z
  rw [eq] at h
  have := s.nonneg (s.cup ac z)
  omega

end LinearMatroid.IdealDrops
