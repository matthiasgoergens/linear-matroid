import LinearMatroid.ReadKeys
import LinearMatroid.GraphAnchor
import LinearMatroid.ScanTotals

namespace LinearMatroid.ReadLimit

/-- Normalised form of the two moment inequalities. Let x be
the conditional count, y the unconditional count times 2^(m/8).
The small coefficient left by the moment upper bound is at most 1/2. -/
theorem flags (x y r : Rat) (bayes : y ≤ x)
    (moment : x ≤ 4*r + y/2) : x ≤ 8*r ∧ y ≤ 8*r := by grind

/-- Disjoint surprise bands. Each realised flag can be charged at
most twice in the sole band that contains it. -/
theorem bands (lo hi : Nat → Rat) (sep : ∀ i j, i < j → hi i ≤ lo j)
    (w : Rat) (i j : Nat) (a : lo i < w) (b : w ≤ hi i)
    (c : lo j < w) (d : w ≤ hi j) : i = j := by
  rcases Nat.lt_trichotomy i j with l | e | l
  · have := sep i j l
    grind
  · exact e
  · have := sep j i l
    grind

/-- Rβ times the saved weight is paid for either by one pair event
per destination or by single-key tests after sending all reports. -/
theorem price (r h v info extra : Rat) (hr : 1 ≤ r) (hv : 0 ≤ v)
    (p : Rat) (hp : 0 ≤ p) (cap : p ≤ 1)
    (cases : (v ≤ 64*r*h ∧ p*h ≤ 2*r*info ∧ extra = 0) ∨
      (64*r*h ≤ v ∧ v ≤ 2*r*info ∧ extra ≤ 4*h)) :
    p*v + 128*r*r*extra ≤ 128*r*r*info := by
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have e := Rat.mul_nonneg hp (show (0:Rat) ≤ 64*r*h - v by grind)
    have f := Rat.mul_nonneg (show (0:Rat) ≤ r by grind)
      (show (0:Rat) ≤ 2*r*info-p*h by grind)
    subst extra
    grind
  · have e := Rat.mul_nonneg (show 0 ≤ r by grind) (show 0 ≤ 4*h-extra by grind)
    have d : v + 4*r*extra ≤ 4*r*info := by grind
    have f := Rat.mul_nonneg (show 0 ≤ r by grind)
      (show 0 ≤ 4*r*info - (v + 4*r*extra) by grind)
    have g := Rat.mul_nonneg (show 0 ≤ 32*r-p by grind) hv
    grind

theorem absorb (work good base : Rat) (nonneg : 0 ≤ base)
    (a : work ≤ base + 2*good + work/4)
    (b : good ≤ work/16 + base) : work ≤ 5*base := by grind

/-- In the divergence extension select a thin random subset of
targets. Expected distinct hits are at least p times half the
number of requests, at a cost of 16r per selected target. -/
theorem thin (p a edges gain r : Rat) (hp : 0 < p)
    (budget : gain ≤ 0) (bound : p*(edges/2 - 16*r*a) ≤ gain) :
    edges ≤ 32*r*a := by
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos hp (show 0 < edges/2 - 16*r*a by grind)
  grind

end LinearMatroid.ReadLimit
