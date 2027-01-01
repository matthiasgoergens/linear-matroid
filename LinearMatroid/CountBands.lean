import LinearMatroid.RowSketch

/-! Repeated-key repair by successively expanding a band of free copies. -/
namespace LinearMatroid.CountBands

/-- Exactly the errors outside the band, using truncated subtraction. -/
theorem outside (target guess width : Nat) :
    (guess - width - target) + (target - (guess+width)) =
      (guess - target + (target - guess)) - width := by omega

theorem tail (e w : Nat) : w * (e-w) ≤ e*e := by
  by_cases h : w ≤ e
  · exact Nat.mul_le_mul h (Nat.sub_le _ _)
  · rw [Nat.sub_eq_zero_of_le (by omega : e ≤ w), Nat.mul_zero]
    exact Nat.zero_le _

/-- Use the old lifted answer as the prediction on the next band.
a and b count discrepancies from truth of the two lifts. -/
theorem movement (a b before after k : Nat)
    (old : a ≤ 2*before) (new : b ≤ 2*after)
    (nested : after ≤ before) (triangle : k ≤ a+b) :
    k ≤ 4*before := by omega

/-- Two applications of square repair. Here q is the reciprocal
sampling rate. All inequalities have been cleared of denominators. -/
theorem twice (q volume errors child leaves : Rat)
    (pos : 1 ≤ q)
    (first : q*child ≤ 2*volume + 2*q*q*errors)
    (second : q*leaves ≤ 2*child + 4*q*q*errors) :
    q*q*leaves ≤ 4*volume + 4*q*q*errors + 4*q*q*q*errors := by
  have := Rat.mul_le_mul_of_nonneg_left second (show 0 ≤ q by grind)
  grind

/-- s = 2^j, q = s², width multiplier s³. -/
theorem stage (s D volume errors leaves : Rat)
    (pos : 1 ≤ s) (nonneg : 0 ≤ errors)
    (size : volume ≤ 2*s*s*s*D) (loss : s*s*s*errors ≤ 32*D)
    (bill : s*s*s*s*leaves ≤ 4*volume + 4*s*s*s*s*errors +
      4*s*s*s*s*s*s*errors) : s*leaves ≤ 264*D := by
  have h : 1 ≤ s*s := by
    have := Rat.mul_le_mul_of_nonneg_left pos (show 0 ≤ s by grind)
    grind
  have p : 0 < s*s*s := Rat.mul_pos (by grind) (by grind)
  have a := Rat.mul_le_mul_of_nonneg_left loss (Rat.le_of_lt p)
  have b := Rat.mul_le_mul_of_nonneg_left h
    (Rat.mul_nonneg (show 0 ≤ s*s*s*s by
      have := Rat.mul_nonneg (show 0 ≤ s*s by grind) (show 0 ≤ s*s by grind)
      grind) nonneg)
  apply Rat.le_of_mul_le_mul_left _ p
  grind

end LinearMatroid.CountBands
