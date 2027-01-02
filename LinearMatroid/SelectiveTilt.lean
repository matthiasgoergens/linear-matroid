import LinearMatroid.JointTilt

/-! Localised one-sided edits of a half sample. -/
namespace LinearMatroid.SelectiveTilt

/-- Both signs follow by bounding the change in the final survivor count.
The extra 'gap' is the volume saved against n/2+2r. -/
theorem down (h m r f l d : Rat)
    (pos : 0 < h) (small : h ≤ 1/2) (mass : 0 ≤ m)
    (forecast : l ≤ (1/2-h)*m)
    (count : (1/2-h/2)*d ≤ l/2)
    (rank : (1/2-h/2)*d + (f-d)/2 ≤ r) :
    f - h*m/2 + h*h*m/3 ≤ 2*r := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (show (1-h)*d ≤ (1/2-h)*m by grind) (Rat.le_of_lt pos)
  have b := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt pos) (Rat.le_of_lt pos))
    (Rat.mul_nonneg mass (show 0 ≤ 1+2*h by grind))
  have c := Rat.mul_le_mul_of_nonneg_left
    (show f - 2*r ≤ h*d by grind) (show 0 ≤ 1-h by grind)
  apply Classical.byContradiction
  intro hn
  have fail : 2*r < f - h*m/2 + h*h*m/3 := by grind
  have := Rat.mul_lt_mul_of_pos_left fail (show 0 < 1-h by grind)
  grind

theorem up (h m r f u d : Rat)
    (pos : 0 < h) (small : h ≤ 1/2) (mass : 0 ≤ m)
    (forecast : (1/2+h)*m ≤ u)
    (count : u ≤ (1+h)*d)
    (rank : (1/2+h/2)*d + (f-d)/2 ≤ r) :
    f + h*m/2 + h*h*m/3 ≤ 2*r := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (show (1/2+h)*m ≤ (1+h)*d by grind) (Rat.le_of_lt pos)
  have b := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt pos) (Rat.le_of_lt pos))
    (Rat.mul_nonneg mass (show 0 ≤ 1-2*h by grind))
  have c := Rat.mul_le_mul_of_nonneg_left rank (show 0 ≤ 1+h by grind)
  apply Classical.byContradiction
  intro hn
  have fail : 2*r < f + h*m/2 + h*h*m/3 := by grind
  have := Rat.mul_lt_mul_of_pos_left fail (show 0 < 1+h by grind)
  grind

/-- Pinning a set of predicted global winners. -/
theorem pin (n m k f r : Rat) (rank : k + (f-k)/2 ≤ r) :
    (n-m)/2 + m + f ≤ n/2 + 2*r - (k-m/2) := by grind

/-- If a mask B misses k winners, restricting to B preserves every
other winner. The same bound holds for forced membership batches. -/
theorem spill (n correct wrong newWins missed : Nat)
    (kept : n = correct + missed) (rank : correct + newWins ≤ n)
    (total : wrong = newWins + missed) : wrong ≤ 2*missed := by omega

/-- The filter comparison overhead stays bounded as the terminal
solver label price L is increased. -/
theorem conversion (n work rate L volume k h : Rat)
    (pos : 0 ≤ rate) (cheap : L ≤ 2*rate) (scan : 0 ≤ work)
    (bill : work + L/2*volume ≤ 3*n + 48*h*L*k) :
    L*(work + rate*volume) ≤ rate*(6*n + 96*h*L*k) := by
  have := Rat.mul_le_mul_of_nonneg_left bill pos
  have := Rat.mul_le_mul_of_nonneg_right cheap scan
  grind

end LinearMatroid.SelectiveTilt
