import LinearMatroid.Posterior

/-! Tests using one comparison incident with a pivot. -/
namespace LinearMatroid.PivotGain
open Posterior

/-- A comparator with probability t of true changes one membership
probability from p to a or b. c is its covariance with that bit. -/
def gain (t p a b : Rat) := t*(a-p)*(a-p) + (1-t)*(b-p)*(b-p)
def cov (t p a : Rat) := t*a - t*p

theorem signal (t p a b : Rat) (avg : p = t*a + (1-t)*b) :
    cov t p a * cov t p a = var t * gain t p a b := by
  subst p
  unfold cov var gain
  grind

theorem rare (t p a b : Rat) (avg : p = t*a + (1-t)*b)
    (lo : 0 ≤ t) (hi : t ≤ 1) (ha : a ≤ 1) (hb : 0 ≤ b) :
    cov t p a ≤ var t := by
  have h : 0 ≤ var t := (bounded t lo hi).1
  have := Rat.mul_le_mul_of_nonneg_left (show a-b ≤ 1 by grind) h
  unfold var at *
  unfold cov
  grind

/-- A label of membership probability p loses only if the prefix
preceding it has slack at least p. Here w is its actual greedy bit. -/
theorem predecessor (p w before after : Rat)
    (link : after = before + w - p)
    (pos : 0 ≤ before) (nonneg : 0 ≤ after) (bit : w = 0 ∨ w = 1) :
    p*(1-w) ≤ before := by rcases bit with h|h <;> subst w <;> grind

/-- Conditional split of the expected slack at a pivot. A mask event
determines when the chosen label is in the queried prefix. -/
theorem sumSignal {α : Type} (xs : List α) (p t a : α → Rat) :
    (xs.map (fun x => t x * a x)).sum - (xs.map (fun x => t x * p x)).sum =
      (xs.map (fun x => cov (t x) (p x) (a x))).sum := by
  induction xs with
  | nil => simp [Rat.sub_self]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    unfold cov at *
    grind

theorem find {α : Type} (xs : List α) (f cap : α → Rat)
    (large : (xs.map cap).sum < (xs.map f).sum) :
    ∃ x ∈ xs, cap x < f x := by
  induction xs with
  | nil => simp at large
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at large
    by_cases h : cap x < f x
    · exact ⟨x,by simp,h⟩
    obtain ⟨y,hy,better⟩ := ih (by grind)
    exact ⟨y,List.mem_cons_of_mem _ hy,better⟩

/-- Remove the pivot from the candidate basis objective. The bound
from the prefix before it applies to every basis. The bound from
the prefix including it gives an extra term if the basis contains it. -/
theorem profile (s p price score inc : Rat)
    (first : score ≤ price + s)
    (second : score + inc ≤ price + s + p) :
    score - price + max 0 (inc-p) ≤ s := by grind

end LinearMatroid.PivotGain
