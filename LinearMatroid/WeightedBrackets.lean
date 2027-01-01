import LinearMatroid.PriceBrackets

/-! Widths below the price lattice spacing can be skipped entirely.
All ratios have been cleared. -/
namespace LinearMatroid.WeightedBrackets

/-- The first moment of an integral increment is bounded by its
second moment. The claim need not hold for the averaged support. -/
theorem integralMoment (x : Nat) : x ≤ x*x := by
  cases x with
  | zero => decide
  | succ n => exact Nat.le_mul_of_pos_right _ (by omega)

/-- For a narrow coordinate, the expected loss (after rescaling)
is at most its mean increment. Here t = s^5, and energy is the
mean squared increment divided by the width. -/
theorem skip (t w loss mean moment energy : Rat)
    (ht : 0 ≤ t) (he : 0 ≤ energy)
    (small : t*w ≤ 256) (a : loss ≤ mean)
    (b : mean ≤ moment) (c : moment ≤ w*energy) :
    t*loss ≤ 256*energy := by
  have x := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a (Rat.le_trans b c)) ht
  have y := Rat.mul_le_mul_of_nonneg_right small he
  grind

/-- Otherwise the outward rounding of both ends costs at most
another two radii, including the unit lattice spacing. -/
theorem wide (p r low high center : Rat)
    (wide : 1 ≤ p*r)
    (a : center-p*r-1 ≤ low) (b : high ≤ center+p*r+1) :
    high-low ≤ 4*p*r := by grind

/-- Shrink the widths by the square root of the sampling rate.
The weighted energy is additive in the sampled terms. -/
theorem rescale (t widths energy childWidths childEnergy : Rat)
    (pos : 0 < t) (w : t*childWidths ≤ widths)
    (e : t*t*childEnergy ≤ t*energy) :
    t*(childWidths+childEnergy) ≤ widths+energy := by
  have h : t*childEnergy ≤ energy := by
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  grind

end LinearMatroid.WeightedBrackets
