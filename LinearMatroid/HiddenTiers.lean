import LinearMatroid.SuffixLoss

/-! Two depth budgets for recursive samples. Each successful split
increases depth. A retry leaves depth unchanged. -/
namespace LinearMatroid.HiddenTiers

/-- The reciprocal sample rate is 64*(j+1)^2.  Multiply out the
budget (1 + 1/(j+1)) for copies of one particular label. -/
theorem copies (j : Nat) :
    (64*(j+1)^2+1)*(j+3)*(j+1) ≤ 64*(j+1)^2*(j+2)*(j+2) := by
  grind

/-- Geometrically shrinking total size pays for quadratic precision.
The potential at depth j per live label is 128*(j+256)^2. -/
theorem precision (j : Nat) :
    64*(j+1)^2 + 63*128*(j+257)^2 ≤ 64*128*(j+256)^2 := by
  grind

/-- Expected total child volume for the row option. Here r is
the reciprocal sample rate, w local winners, h suspended outsiders. -/
theorem shrink (s w h r sample residual : Rat)
    (size : w+h ≤ s) (rate : 64 ≤ r) (score : s ≤ 16*(w-r*h))
    (draw : r*sample = w+h) (nn : 0 ≤ sample) (nh : 0 ≤ h)
    (filter : residual ≤ s-(w+h)+r*h) :
    32*(sample+residual) ≤ 31*s := by
  have := Rat.mul_nonneg (show 0 ≤ r-64 by grind) nn
  grind

/-- On a retry, cheap labels before the reserved suffix account for
most reports, even if the expensive labels are placed adversarially. -/
theorem eligible (s q small bad tails good : Rat)
    (pivots : 32*q ≤ s) (groups : 64*small ≤ 9*s)
    (heavy : 64*bad ≤ s) (reserve : 64*tails ≤ s)
    (count : s ≤ q+small+bad+tails+good) : 51*s ≤ 64*good := by
  grind

/-- Unsuccessful visits have total weighted volume u, successful
visits v. Charge failures to information and successes. -/
theorem pair (u v H A B cost : Rat)
    (surprise : 31*u ≤ 32*H)
    (replay : 256*A ≤ 206*u+512*v+256*cost)
    (chain : H ≤ A+B) (nn : 0 ≤ u) :
    u ≤ 8*(2*v+cost+B) := by grind

theorem streams (u v H fee info cost : Rat)
    (surprise : 31*u ≤ 32*(H+info))
    (replay : 256*H ≤ 103*u+256*v+256*cost+64*H+256*fee)
    (nn : 0 ≤ u) (ni : 0 ≤ info) :
    u ≤ 4*(v+cost+fee+info) := by grind


/-- A sequence of expected loads of a fixed label. At depth j, x
copies stop and the continuing mass may branch at rate 1 + 1/r.
The next generation can have smaller mass if traversal is cut off. -/
inductive Loads : Nat → Rat → List Rat → Prop where
  | done (j : Nat) (a : Rat) (ha : 0 ≤ a) : Loads j a []
  | step (j : Nat) (a x b : Rat) (xs : List Rat)
      (hx : 0 ≤ x) (le : x ≤ a)
      (next : 64*((j : Rat)+1)^2*b ≤ (64*((j : Rat)+1)^2+1)*(a-x))
      (tail : Loads (j+1) b xs) : Loads j a (x::xs)

theorem stopBudget {j : Nat} {a : Rat} {xs : List Rat} (h : Loads j a xs) :
    ((j : Rat)+1)*xs.sum ≤ ((j : Rat)+2)*a := by
  induction h with
  | done j a ha =>
    have := Rat.natCast_nonneg (a := j)
    have := Rat.mul_nonneg (show 0 ≤ (j : Rat)+2 by grind) ha
    simp only [List.sum_nil]
    grind
  | step j a x b xs hx le next tail ih =>
    have hj : 0 ≤ (j : Rat) := Rat.natCast_nonneg
    simp only [Rat.natCast_add, List.sum_cons] at *
    have slack := Rat.mul_nonneg (show 0 ≤ a-x by grind)
      (show 0 ≤ 63*(j : Rat)+61 by grind)
    have one := Rat.mul_nonneg (show 0 ≤ (j : Rat)+3 by grind)
      (show 0 ≤ (64*((j : Rat)+1)^2+1)*(a-x)-64*((j : Rat)+1)^2*b by grind)
    have two := Rat.mul_nonneg (show 0 ≤ 64*((j : Rat)+1)^2 by
      have := Rat.mul_nonneg hj hj
      grind) (show 0 ≤ ((j : Rat)+3)*b-((j : Rat)+2)*xs.sum by grind)
    apply Classical.byContradiction
    intro bad
    have hb : 0 < ((j : Rat)+1)*xs.sum - ((j : Rat)+2)*(a-x) := by grind
    have mult := Rat.mul_pos (show 0 < 64*((j : Rat)+1)*((j : Rat)+2) by
      have := Rat.mul_nonneg hj hj
      grind) hb
    grind

theorem stopped {xs : List Rat} (h : Loads 0 1 xs) : xs.sum ≤ 2 := by
  have := stopBudget h
  simp at this
  grind
end LinearMatroid.HiddenTiers
