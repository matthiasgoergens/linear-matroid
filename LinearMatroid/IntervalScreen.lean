import Std

/-! Screening improving exchanges by truncated lists of distinct lower keys.
All positions are in the original strict order, including sentinel slots. -/
namespace LinearMatroid.IntervalScreen

variable {α : Type}

structure Screen (α : Type) where
  pos : α → Nat
  lo : α → Nat
  hi : α → Nat
  edge : α → α → Prop
  lower : ∀ x, lo x ≤ pos x
  upper : ∀ x, pos x ≤ hi x
  proxy : ∀ b x, edge b x → lo b ≤ lo x
  /-- The first omitted key, or none if the list was exhausted. -/
  stop : Nat → Option Nat
  cap : Nat
  /-- The cap counts distinct retained keys, all before the omitted key. -/
  gap : ∀ a z, stop a = some z → a + cap ≤ z
  shown : Nat → Nat → Prop
  prefixKeys : ∀ b x, edge b x → (∀ z, stop (lo b) = some z → hi b < z) →
    lo x ≤ hi b → shown (lo b) (lo x)

variable (s : Screen α)

def flagged (b : α) := ∃ z, s.stop (s.lo b) = some z ∧ z ≤ s.hi b

def visible (b x : α) :=
  s.edge b x ∧ s.shown (s.lo b) (s.lo x) ∧ s.lo x ≤ s.hi b

def narrow (t : Nat) (x : α) := s.hi x ≤ s.lo x + t

def fits (t : Nat) (drop : α → Prop) (f : α → Nat) :=
  (∀ b, flagged s b → drop b) ∧
  ∀ b x, ¬drop b → ¬drop x → visible s b x →
    f b ≤ f x + t ∧ f x ≤ f b + 2*t

theorem retained (b x : α) (e : s.edge b x) (improves : s.pos x < s.pos b)
    (ok : ¬flagged s b) : visible s b x := by
  have low := s.lower x
  have up := s.upper b
  have h : s.lo x ≤ s.hi b := by omega
  exact ⟨e, s.prefixKeys b x e (fun z eq => Nat.lt_of_not_ge
    (fun bad => ok ⟨z, eq, bad⟩)) h, h⟩

/-- The unknown true exceptions are feasible for the public search. -/
theorem witness (t : Nat) (size : t < s.cap) :
    fits s t (fun x => ¬narrow s t x) s.pos := by
  constructor
  · rintro b ⟨z,eq,h⟩ good
    have := s.gap _ _ eq
    unfold narrow at good
    omega
  · intro b x hb hx edge
    have a := Classical.byContradiction hb
    have c := Classical.byContradiction hx
    unfold narrow at a c
    have := s.proxy b x edge.1
    have := edge.2.2
    have := s.lower x
    have := s.lower b
    have := s.upper b
    have := s.upper x
    omega

/-- Any feasible deletion and layout work, even when none of the true
exceptions were deleted. -/
theorem transfer (t : Nat) (drop : α → Prop) (f : α → Nat)
    (h : fits s t drop f) (b x : α) (hb : ¬drop b) (hx : ¬drop x)
    (e : s.edge b x) (improves : s.pos x < s.pos b) :
    f b ≤ f x + t ∧ f x ≤ f b + 2*t :=
  h.2 b x hb hx (retained s b x e improves (fun bad => hb (h.1 b bad)))

end LinearMatroid.IntervalScreen
