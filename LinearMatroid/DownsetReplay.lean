import LinearMatroid.LabelFilter
import LinearMatroid.InversionMatch

/-! Recursion on retained keys without restricting the underlying order promise. -/
namespace LinearMatroid.DownsetReplay
open InversionMatch Freeze LabelFilter
variable {α β : Type}

/-- The time of an old key is its earliest retained successor, or
a common final time. Here P is reflexive. -/
structure Delay (P : α → α → Prop) (w : α → Nat) (S : Mask α) where
  time : α → Nat
  top : Nat
  bound : ∀ i, w i < top
  early : ∀ i j, P i j → S j → time i ≤ w j
  source : ∀ i, time i = top ∨ ∃ j, P i j ∧ S j ∧ time i = w j

namespace Delay
variable {P : α → α → Prop} {w : α → Nat} {S : Mask α}
    (D : Delay P w S)

theorem later (ordered : ∀ i j, P i j → w i ≤ w j) (i : α) : w i ≤ D.time i := by
  rcases D.source i with h | ⟨j,p,_,h⟩
  · rw [h]; exact Nat.le_of_lt (D.bound i)
  · rw [h]; exact ordered _ _ p

theorem fixed (ordered : ∀ i j, P i j → w i ≤ w j)
    (i : α) (refl : P i i) (hit : S i) : D.time i = w i :=
  Nat.le_antisymm (D.early i i refl hit) (D.later ordered i)

theorem mono (tr : ∀ i j k, P i j → P j k → P i k)
    (i j : α) (edge : P i j) : D.time i ≤ D.time j := by
  rcases D.source j with h | ⟨k,p,s,h⟩
  · rw [h]
    rcases D.source i with e | ⟨k,_,_,e⟩
    · exact Nat.le_of_eq e
    · rw [e]; exact Nat.le_of_lt (D.bound k)
  · rw [h]; exact D.early _ _ (tr _ _ _ edge p) s

/-- This is precisely the union of downsets used by the filter. -/
theorem before (i x : α) : D.time i < w x ↔ ∃ j, S j ∧ w j < w x ∧ P i j := by
  constructor
  · intro h
    rcases D.source i with e | ⟨j,p,s,e⟩
    · have := D.bound x; omega
    · exact ⟨j,s,by omega,p⟩
  · rintro ⟨j,s,l,p⟩
    exact Nat.lt_of_le_of_lt (D.early i j p s) l
end Delay

/-- Every winning occurrence forces a positive gain of its key's
whole downset over all cheaper sampled downsets. -/
theorem retained (M : Rank β) (xs : List β) (full : ∀ z, z ∈ xs)
    (key : β → α) (P : α → α → Prop) (w : α → Nat)
    (refl : ∀ i, P i i) (ordered : ∀ i j, P i j → w i ≤ w j)
    (S : Mask α) (p : Order β)
    (blocks : ∀ i j, w (key i) < w (key j) → p.pos i < p.pos j)
    (x : β) (yes : win M p x) :
    let A := fun z => ∃ j, S j ∧ w j < w (key x) ∧ P (key z) j
    let B := fun z => P (key z) (key x)
    M.r A < M.r (join A B) := by
  apply (raises M xs full _ _).mpr
  refine ⟨x,refl _,Rank.smaller ?_ yes⟩
  rintro z ⟨j,_,lt,h⟩
  exact blocks _ _ (Nat.lt_of_le_of_lt (ordered _ _ h) lt)

/-- Keys carrying winners are fixed. In a collision, let the retained
key follow all keys delayed to it, preserving its internal order. -/
theorem persists (M : Rank β) (p q : Order β) (w t : β → Nat)
    (old : ∀ i j, w i < w j → p.pos i < p.pos j)
    (new : ∀ i j, q.pos i < q.pos j → t i ≤ t j)
    (delay : ∀ i, w i ≤ t i)
    (ties : ∀ i j, w i = w j → q.pos i < q.pos j → p.pos i < p.pos j)
    (x : β) (same : t x = w x) (yes : win M p x) : win M q x := by
  apply Rank.smaller _ yes
  intro i h
  have a := new i x h
  have b := delay i
  rcases Nat.lt_or_eq_of_le (show w i ≤ w x by omega) with lt | eq
  · exact old i x lt
  · exact ties i x eq h

end LinearMatroid.DownsetReplay
