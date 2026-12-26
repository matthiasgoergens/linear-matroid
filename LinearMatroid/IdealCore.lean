import LinearMatroid.Posterior
import LinearMatroid.SwapComponents

/-! Auxiliary matroids whose greedy decisions imply true wins. -/
namespace LinearMatroid.IdealCore
open SwapComponents
variable {α : Type}

def cut (p : α → α → Prop) (U A : Mask α) : Mask α :=
  fun z => ∀ y, U y → (y = z ∨ p y z) → A y

def inside (U A : Mask α) : Mask α := fun y => A y ∧ U y

theorem largest (p : α → α → Prop)
    (tr : ∀ x y z, p x y → p y z → p x z)
    (U A : Mask α) (hi : ideal p A) :
    ideal p (cut p U A) ∧ inside U (cut p U A) = inside U A ∧
      ∀ I, ideal p I → inside U I = inside U A → Sub I (cut p U A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab hb y hy h
    exact hb y hy (Or.inr (h.elim (fun e => e.symm ▸ hab) (fun g => tr y a b g hab)))
  · funext z
    exact propext ⟨fun h => ⟨h.1 z h.2 (.inl rfl),h.2⟩,
      fun h => ⟨fun y _ e => e.elim (fun g => g.symm ▸ h.1) (fun g => hi y z g h.1),h.2⟩⟩
  · intro I hj same z hz y hy e
    have u : inside U I y :=
      ⟨e.elim (fun g => g.symm ▸ hz) (fun g => hj y z g hz),hy⟩
    rw [same] at u
    exact u.1

def wins (M : Rank α) (A : Mask α) (x : α) := M.r A < M.r (add x A)

/-- The maximal prefix with the same visible labels is enough for
testing the auxiliary rank. -/
theorem test (M N : Rank α) (p : α → α → Prop)
    (tr : ∀ x y z, p x y → p y z → p x z) (U : Mask α) :
    (∀ A x, ideal p A → avail p A x → U x →
      wins N (inside U A) x → wins M A x) ↔
    (∀ A x, ideal p A → avail p A x → U x →
      wins N (inside U A) x → wins M (cut p U A) x) := by
  constructor
  · intro h A x hi ha hx hw
    obtain ⟨hc,he,hm⟩ := largest p tr U A hi
    have sub := hm A hi rfl
    apply h _ x hc ⟨fun g => ha.1 (g x hx (.inl rfl)), fun y e => sub y (ha.2 y e)⟩ hx
    rwa [he]
  · intro h A x hi ha hx hw
    exact Rank.smaller ((largest p tr U A hi).2.2 A hi rfl) (h A x hi ha hx hw)

open Freeze

/-- In one bucket with earlier prefix A and new prefix B, every
locally spanned set S charges the loss in remaining seed rank. -/
theorem bucket (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A B S C : Mask α) (ab : Sub A B) (sb : Sub S B)
    (span : M.r (join (join C A) S) = M.r (join C A)) :
    M.r (join C B) + M.r (join A S) ≤ M.r (join C A) + M.r B := by
  have h := Posterior.rankSubmod M xs full (join (join C A) S) B
  have e : join (join (join C A) S) B = join C B := by
    funext x
    have := ab x
    have := sb x
    simp only [join]
    grind
  rw [e,span] at h
  have low := dr M xs full (A := join A S)
    (B := fun x => join (join C A) S x ∧ B x)
    (by intro x; have := ab x; have := sb x; simp only [join]; grind) B
  rw [show join (join A S) B = B by
        funext x; have := ab x; have := sb x; simp only [join]; grind,
      show join (fun x => join (join C A) S x ∧ B x) B = B by
        funext x; simp [join]] at low
  omega

end LinearMatroid.IdealCore

namespace LinearMatroid.IdealCore.Eight

/-- Bits 0..4 are a..e and 5..7 are x,y,z. -/
def bit (s i : Nat) : Nat := (s >>> i) % 2
def count (s : Nat) : Nat := ((List.range 8).map (bit s)).sum
def pred (rev : Bool) : Nat → Nat :=
  if rev then fun i => [32,96,64,128,128,0,0,0][i]! else
    fun i => [0,0,0,0,0,3,6,24][i]!

def skips (rev : Bool) (s : Nat) : Nat :=
  ((List.range 8).filter fun i => bit s i == 1 || decide (4 ≤ count (s ||| pred rev i))).length

def ok (s : Nat) : Bool :=
  decide (skips false s ≤ 2 * min 4 (count s)) &&
  decide (skips true s ≤ 2 * min 4 (count s))

def legal (s : Nat) : Bool :=
  (List.range 8).all fun i => bit s i == 0 || (s ||| pred false i) == s

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem obstruction : ∀ s : Fin 256, ok s.val = true := by decide +kernel

theorem firstThree : ∀ s : Fin 256, legal s.val = true →
    count (s.val &&& 31) < 3 → count s.val < 4 := by decide +kernel

end LinearMatroid.IdealCore.Eight
