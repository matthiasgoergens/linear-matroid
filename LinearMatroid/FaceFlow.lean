import LinearMatroid.FaceSurplus

/-! Weighted Hall cuts on a fractional basis. -/
namespace LinearMatroid.FaceFlow
open FaceVotes HalfVotes FaceWidth
variable {α : Type}

/-- All of Z may be used as donors. Only the donors outside the
recipient set are rounded independently. -/
theorem boundary (K : Rank α) (T : Mask (Mask α)) (w : α → Nat) (Z : Mask α) :
    let P := plus (edge T w) Z
    let A := fun x => Z x ∧ ¬P x
    (∀ x y, A x → A y → ¬edge T w x y) ∧
      Closed T w (fun x => vote K P A x ∨ P x) := by
  intro P A
  constructor
  · intro x y hx hy e
    exact hy.2 ⟨x,hx.1,e⟩
  exact forward _ Z (vote K P A) (fun h g => along h g) (fun _ h => h.1.1)

def donor (x ρ : Rat) := min x (1-ρ)
def recipient (x ρ : Rat) := min (1-x) ρ

theorem caps (x ρ : Rat) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hr : 0 ≤ ρ) (hi : ρ ≤ 1) :
    donor x ρ - recipient x ρ = x-ρ ∧
    (1-ρ)*x ≤ donor x ρ ∧ donor x ρ ≤ 1-ρ ∧ donor x ρ ≤ x ∧
    0 ≤ donor x ρ ∧ 0 ≤ recipient x ρ := by
  have := Rat.mul_nonneg hr hx
  have := Rat.mul_nonneg (show 0 ≤ 1-ρ by grind) (show 0 ≤ 1-x by grind)
  unfold donor recipient
  grind

/-- Aggregate the cap bounds on the recipient set P, the positive
votes I and the other boundary labels J. dZ counts all proposed
donors, including any that themselves received an arrow. -/
theorem hall (ρ p i q kQ kL cP cJ dP aP dI dJ dZ : Rat)
    (size : q = p+i) (rank : kQ = kL+i)
    (face : cP+cJ ≤ kL)
    (balance : dP-aP = cP-ρ*p)
    (yes : dI ≤ (1-ρ)*i) (no : dJ ≤ cJ)
    (split : dZ ≤ dP+dI+dJ) :
    dZ-aP ≤ kQ-ρ*q := by
  rw [size, rank]
  grind

/-- Restrict the Hall computation to the sample. Only deficit at
external recipients must be paid. -/
theorem localize (dZ aInside externalNet cOutside ρ pOutside loss : Rat)
    (balance : externalNet = cOutside-ρ*pOutside)
    (budget : ρ*pOutside-cOutside ≤ loss) :
    dZ-aInside-loss ≤ dZ-aInside+externalNet := by grind

/-- Pair transitions run strictly downhill in the cheap-end price.
The pair order here is chosen by comparisons, not by numeric gaps. -/
theorem downhill (w : α → Nat) (lo hi : Nat → α)
    (ordered : ∀ j, w (lo j) < w (hi j)) (i j : Nat)
    (step : w (hi j) < w (lo i)) : w (lo j) < w (lo i) :=
  Nat.lt_trans (ordered j) step

/-- If the possible returns into Z's neighbourhood hit h low-mass
endpoints, those cost λ each. The only other loss is the initial
coordinate deficit on that neighbourhood. -/
theorem pairs (ρ stepSize z h p gain loss kQ q initial final : Rat)
    (nonneg : 0 ≤ stepSize) (base : ρ*p-initial ≤ loss)
    (movement : final = initial+stepSize*(gain-h)) (received : z ≤ gain)
    (rounding : final-ρ*p ≤ kQ-ρ*q) :
    stepSize*(z-h)-loss ≤ kQ-ρ*q := by
  have := Rat.mul_le_mul_of_nonneg_left received nonneg
  grind

end LinearMatroid.FaceFlow
