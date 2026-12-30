import LinearMatroid.ScanAdvice
import LinearMatroid.LatticeRounds

/-! Conditional expected active children, with a common denominator N.
p = w^4 directions, w = 2^D, D = child side times overhead. -/
namespace LinearMatroid.ScanRounds
open ScanAdvice

theorem power (d : Nat) : d ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have := Nat.two_pow_pos d
    rw [Nat.pow_succ]
    omega

/-- The comparison between two used rows tests t ≥ u. -/
theorem decoder (B t u z : Int) (pos : 0 < B) :
    2*t*B + z > z + 2*u*B - 1 ↔ u ≤ t := by
  constructor
  · intro h
    apply Int.le_of_not_gt
    intro k
    have := Int.mul_lt_mul_of_pos_right (show 2*t < 2*u by omega) pos
    omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_right (show 2*u ≤ 2*t by omega) (by omega : 0 ≤ B)
    omega

/-- A small report is paid for by pair collisions alone. -/
theorem tiny (s w d hits N : Nat) (scale : d ≤ w) (pos : 0 < w)
    (small : s ≤ w*w) (pairs : w*w*(w*w)*hits ≤ s*s*N) :
    d*hits ≤ s*N := by
  have a := Nat.mul_le_mul_left w small
  have b := Nat.mul_le_mul_right (w*(w*w)) (show 1 ≤ w by omega)
  have r : d*s ≤ w*w*(w*w) := by
    rw [Nat.mul_assoc w w (w*w)]
    exact Nat.le_trans (Nat.mul_le_mul scale small) (by
      simpa [Nat.mul_assoc] using b)
  by_cases z : s = 0
  · subst s
    simp [Nat.mul_eq_zero,Nat.ne_of_gt pos] at pairs
    simp [pairs]
  have c := Nat.le_trans (Nat.mul_le_mul_right hits r) pairs
  rw [Nat.mul_comm d s,Nat.mul_assoc,Nat.mul_assoc s s] at c
  exact Nat.le_of_mul_le_mul_left c (by omega)

/-- A large report either pays at least D per label or its packing
is at most w. A single packing maximum covers all clean parents. -/
theorem scan (s w d q hits N : Nat) (scale : d ≤ w)
    (large : w*w ≤ s) (paid : 1 ≤ q)
    (pack : q < d → hits ≤ w*N) (ends : hits ≤ s*N) :
    d*hits ≤ q*(s*N) := by
  by_cases h : d ≤ q
  · exact Nat.mul_le_mul h ends
  have a := Nat.mul_le_mul scale (pack (by omega))
  rw [← Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_right N large
  exact Nat.le_trans a (Nat.le_trans b (by simpa using Nat.mul_le_mul_right (s*N) paid))

/-- At most two cuts per large bucket and one per small-bucket label. -/
theorem buckets (s w d z hits N : Nat) (scale : d ≤ w)
    (large : w*w ≤ s) (cuts : hits ≤ (2*w+z)*N) :
    d*hits ≤ (2*s+d*z)*N := by
  have a := Nat.mul_le_mul_left d cuts
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm d 2] at a
  have b := Nat.le_trans (Nat.mul_le_mul_right w scale) large
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (by omega))

theorem damage (L b hits charge : Nat) (active : b*L*hits ≤ charge) :
    L*(2*b*hits) ≤ 2*charge := by
  have h : L*(2*b*hits) = 2*(b*L*hits) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [h]
  omega

end LinearMatroid.ScanRounds
