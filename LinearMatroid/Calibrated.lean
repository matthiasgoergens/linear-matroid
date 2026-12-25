import LinearMatroid.PivotalGraph

/-! Accounting for random greedy priorities with prescribed inclusion
probabilities. Inputs are rational summaries of the integrals. -/
namespace LinearMatroid.Calibrated

/-- Removing excess separation between two groups of shifted scores
does not increase the dual objective for minimisation of raw cost. -/
theorem clipGap (old new oldOffset newOffset excess capacity mass : Rat)
    (h : 0 ≤ excess) (valid : mass ≤ capacity)
    (opt : new = old + excess*capacity)
    (target : newOffset = oldOffset - excess*mass) :
    old + oldOffset ≤ new + newOffset := by
  have := Rat.mul_nonneg h (show 0 ≤ capacity - mass by grind)
  grind

/-- The unconstrained test accepts a prefix of length p. The cost
premium at a realised threshold t, subtracting the linear term, is
half the squared deviation. -/
theorem premium (p t : Rat) :
    t*t/2 - p*p/2 - p*(t-p) = (t-p)*(t-p)/2 := by grind

/-- After averaging the child laws, calibration cancels the prices. -/
theorem cancel (parent child oldPrice newPrice margins energy : Rat)
    (calibrated : oldPrice = newPrice)
    (gap : margins ≤ 2*((child-newPrice)-(parent-oldPrice)))
    (threshold : energy = 2*margins) :
    energy ≤ 4*(child-parent) := by grind

/-- A mass z of partner mismatches can put at most 4s in the
s-neighbourhood of two flat pieces. Use s = z/8. -/
theorem cube (z s near cost : Rat) (scale : 8*s = z)
    (small : near ≤ 4*s) (pay : s*s*(z-near) ≤ cost) :
    z*z*z ≤ 128*cost := by
  have h := Rat.mul_nonneg (show 0 ≤ s*s by
    by_cases u : 0 ≤ s
    · exact Rat.mul_nonneg u u
    have := Rat.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ -s by grind)
    grind)
    (show 0 ≤ z-2*near by grind)
  rw [← scale] at *
  grind

/-- Pairwise changes are bounded by the lost or gained mass. -/
theorem move (a b c old newCost : Rat)
    (ab : c ≤ a) (ba : c ≤ b)
    (l : (a-c)*(a-c)*(a-c) ≤ 128*old)
    (r : (b-c)*(b-c)*(b-c) ≤ 128*newCost)
    (nonneg : 0 ≤ old ∧ 0 ≤ newCost) :
    let d := max a b - min a b
    d*d*d ≤ 128*(old+newCost) := by
  intro d
  have mono (x y : Rat) (hx : 0 ≤ x) (hy : x ≤ y) : x*x*x ≤ y*y*y := by
    have h := Rat.mul_nonneg (show 0 ≤ y-x by grind)
      (show 0 ≤ y*y+y*x+x*x by
        have := Rat.mul_nonneg (show 0 ≤ y by grind) hx
        have := Rat.mul_nonneg hx hx
        have := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ y by grind)
        grind)
    grind
  by_cases h : a ≤ b
  · have := mono d (b-c) (by unfold d; grind) (by unfold d; grind)
    grind
  · have := mono d (a-c) (by unfold d; grind) (by unfold d; grind)
    grind

theorem bill (oldCost newCost motion energy left right : Rat)
    (l : left ≤ energy) (r : right ≤ energy)
    (move : motion ≤ 128*(left+right))
    (pay : energy ≤ 4*(newCost-oldCost)) :
    motion ≤ 1024*(newCost-oldCost) := by grind

end LinearMatroid.Calibrated
