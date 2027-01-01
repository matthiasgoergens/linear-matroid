import Std

/-! Centre hidden incidences at their nearer quota endpoint. -/
namespace LinearMatroid.QuotaCorners

/-- Complementing a set of visible labels and the hidden bits in
the row dual. a,b are the visible set size and hidden capacity
on the argument. q is the quota on that argument. -/
theorem dual (a b q totalQ rowRank complementRank : Int) :
    (a + b - rowRank + complementRank) - (b-q) =
      a - rowRank + totalQ + (complementRank - (totalQ-q)) := by omega

/-- Increasing quotas decreases each marginal. On a common prefix
the objective drops between zero and the quota change, so telescoping
gives a one-sided rank bill even after normalisation. -/
theorem telescope (fullBefore emptyBefore fullAfter emptyAfter change : Int)
    (cap : fullBefore - fullAfter ≤ change)
    (down : emptyAfter ≤ emptyBefore) :
    (fullBefore-emptyBefore) - (fullAfter-emptyAfter) ≤ change := by omega

/-- After the down step the new winners are among the old winners.
The up step does the same thing to the complementary masks. -/
theorem masks (a b c : Bool) (down : b = true → a = true)
    (up : b = true → c = true) :
    ((if a != c then 1 else 0) : Nat) ≤
      (if a && !b then 1 else 0) + (if !b && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- At a high endpoint the squared error of the individual
support coordinate is charged to its missing mass. -/
theorem centered (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) :
    x*x ≤ x ∧ (1-x)*(1-x) ≤ 1-x := by
  have := Rat.mul_nonneg lo (show 0 ≤ 1-x by grind)
  grind

/-- A rounded sampled quota y is clipped to its available range.
Distances are measured from the chosen endpoint, with cap the
sampled degree. -/
theorem clip (cap y : Int) (_h : 0 ≤ cap) :
    min (max y 0) cap ≤ max y 0 ∧
    cap - min (max (cap-y) 0) cap ≤ max y 0 := by omega

/-- A nonterminal scale has d*r ≤ pV. Its extra quota cost
fits even when the child has high incidence counts. -/
theorem child (p V H d r next : Rat) (hp : 0 ≤ p) (hh : 0 ≤ H)
    (small : d*r ≤ p*V)
    (cost : next ≤ p*V+p*H+2*d*r) :
    next ≤ 3*p*(V+H) := by
  have := Rat.mul_nonneg hp hh
  grind

end LinearMatroid.QuotaCorners
