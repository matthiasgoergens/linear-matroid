import LinearMatroid.ShuffleBarrier

namespace LinearMatroid.ReferenceBall
open LinearMatroid.ShuffleBarrier

/-- Even after a further s swaps, the surviving reference rows
and late labels suffice for full rank. -/
theorem ball (m t s old late : Nat) (dist : t+s ≤ m)
    (retain : 2*m ≤ old+late+t+s) :
    padded m m (2*m) old late = 2*m := by
  unfold padded
  omega

private theorem rectangle (m a b : Nat) (ha : a ≤ m) (hb : b ≤ m) :
    m*(a+b) ≤ m*m+a*b := by
  have h := Nat.mul_le_mul_right (m-b) ha
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have u := Nat.mul_le_mul_left a hb
  have v := Nat.mul_le_mul_left m hb
  rw [Nat.mul_add, Nat.mul_comm m a]
  omega

/-- Two surviving rectangles and at most 2t changed labels. -/
theorem budget (m a b c d t k removed : Nat) (pos : 0 < m)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (count : 4*m ≤ removed + 2*t + (a+b) + (c+d))
    (edges : a*b + c*d ≤ 4*m*k) :
    2*m ≤ removed + 2*t + 4*k := by
  have h := Nat.mul_le_mul_left m count
  have x := rectangle m a b ha hb
  have y := rectangle m c d hc hd
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_add, Nat.mul_left_comm m 4, Nat.mul_left_comm m 2,
    Nat.mul_assoc 4] at h x y edges ⊢
  omega

/-- The unchanged graph has all D columns below all rows,
and all C columns below all S rows. -/
theorem cap (m a b c d t k removed : Nat)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (count : 4*m ≤ removed + 2*t + (a+b) + (c+d))
    (early : b = 0 ∨ a+c ≤ k) (middle : d = 0 ∨ c ≤ k) :
    2*m ≤ removed + 2*t + k := by omega

end LinearMatroid.ReferenceBall
