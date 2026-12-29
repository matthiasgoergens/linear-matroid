import LinearMatroid.SwingBands
import LinearMatroid.SwapLink
import LinearMatroid.CoverRepair

/-! Charge insertion attempts to a hidden exchange cover. -/
namespace LinearMatroid.SwingCover
open SwapComponents
variable {α : Type}

/-- After sorting the selected vertices, every possible edge goes
between the two shores. Link connectivity gives a matching. -/
theorem finish {p : α → α → Prop} (M : Rank α) (selected : Mask α)
    (tr : ∀ a b c, p a b → p b c → p a c) (irr : ∀ a, ¬ p a a)
    (xs : List α) (o : order p xs) (full : ∀ a, a ∈ xs)
    (cross : ∀ a b, edge M p a b → (selected a ↔ ¬ selected b))
    {x y z : α} (xy : edge M p x y) (xz : edge M p x z) : y = z := by
  apply SwapLink.matching tr irr xs o full _ xy xz
  intro u v a b c
  have := cross _ _ a
  have := cross _ _ b
  have := cross _ _ c
  grind

/-- A failed unit probe rules out any witness fitting its radius.
Positions are gap indices. The distance to the tighter finger in
the grown list cannot exceed the original ground span. -/
theorem radius (slot finger span price credit : Nat)
    (left : slot ≤ finger + span) (right : finger ≤ slot + span)
    (fits : span ≤ 2^price)
    (failed : ¬ (slot ≤ finger + 2^credit ∧ finger ≤ slot + 2^credit)) :
    credit < price := by
  by_cases h : credit < price
  · exact h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
  omega

/-- One unit goes to each endpoint of an uncovered edge. The price of
a successful binary search is charged to its previous unit probes. -/
theorem charge [DecidableEq α] (price : α → Nat) (cover bills : List α)
    (inCover : ∀ x ∈ bills, x ∈ cover)
    (hits : α → Nat)
    (paid : ∀ x ∈ cover, bills.count x ≤ hits x)
    (last : ∀ x ∈ cover, 1 < hits x → hits x - 1 < price x)
    (steps misses searches : Nat) (split : steps ≤ bills.length + misses)
    (work : searches ≤ 2 * steps) :
    2*steps + searches ≤ 4*((cover.map (fun x => 1 + price x)).sum + misses) := by
  have h := CoverRepair.account (fun x => 1 + price x) cover bills inCover (by
    intro x hx
    have := paid x hx
    have := last x hx
    omega)
  omega

/-- Cross-multiplied transfer from admissions to all arrivals that
lack a local rule but have low search score. -/
theorem transfer (count admitted low high k : Nat)
    (split : count ≤ low + high) (prob : low ≤ (1+k)*admitted) :
    count ≤ high + (1+k)*admitted := by omega

end LinearMatroid.SwingCover
