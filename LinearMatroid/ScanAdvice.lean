import LinearMatroid.ChangeScan
import LinearMatroid.ShiftAdvice

/-! Across k different translations a local scan has at most s² addresses,
at most a simultaneous changes per translation and at most s endpoints. -/
namespace LinearMatroid.ScanAdvice

theorem square (d : Nat) : d*d ≤ 2*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 3
    · have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with e|e|e <;> subst d <;> decide
    have p := Nat.mul_le_mul_left d (show 3 ≤ d by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

/-- d is half the address length rounded down, q the scan charge per label. -/
theorem capacity (d k s a q hits : Nat) (scale : 2^d * 2^d ≤ k)
    (paid : 1 ≤ q) (width : a ≤ 2^q)
    (area : hits ≤ s*s) (pack : hits ≤ k*a) (ends : hits ≤ k*s) :
    d*hits ≤ 2*k*(s*q) := by
  by_cases short : d ≤ q
  · have u := Nat.mul_le_mul short ends
    rw [Nat.mul_comm q, Nat.mul_assoc k s q] at u
    rw [Nat.mul_assoc 2]
    omega
  have w := Nat.le_trans width (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show q ≤ d by omega))
  have sq := Nat.mul_le_mul (square d) w
  rw [Nat.mul_assoc 2] at sq
  have small : d*(d*a) ≤ 2*k := by rw [← Nat.mul_assoc]; omega
  have bound : d*hits ≤ 2*k*s := by
    by_cases cheap : d*s ≤ k
    · have v := Nat.mul_le_mul_left d area
      rw [← Nat.mul_assoc] at v
      have := Nat.mul_le_mul_right s cheap
      rw [Nat.mul_assoc 2]
      omega
    · have e : 0 < d := Nat.pos_of_ne_zero (by intro ed; simp [ed] at cheap)
      have v := Nat.mul_le_mul_left k small
      have big := Nat.mul_le_mul_left (2*k) (show k ≤ d*s by omega)
      rw [Nat.mul_comm k (2*k)] at v
      have r := Nat.le_trans v big
      rw [Nat.mul_left_comm k d, Nat.mul_left_comm (2*k) d] at r
      have j := Nat.le_of_mul_le_mul_left r e
      have u := Nat.mul_le_mul_left d pack
      rw [Nat.mul_left_comm d k] at u
      exact Nat.le_trans u j
  rw [← Nat.mul_assoc]
  exact Nat.le_trans bound (by simpa using Nat.mul_le_mul_left (2*k*s) paid)

/-- Add across reports, then average over the k highest scoring shifts. -/
theorem ranked {k d : Nat} (items : List (Nat × Nat)) (kpos : 0 < k)
    (localCap : ∀ p ∈ items, d*p.1 ≤ 2*k*p.2)
    (h : Nat) (top : k*h ≤ (items.map Prod.fst).sum) :
    d*h ≤ 2*(items.map Prod.snd).sum := by
  have all : d*(items.map Prod.fst).sum ≤ 2*k*(items.map Prod.snd).sum := by
    clear top
    induction items with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (localCap p (by simp)) (ih (fun a ha => localCap a (by simp [ha])))
  have q := Nat.le_trans (Nat.mul_le_mul_left d top) all
  rw [Nat.mul_left_comm d k, Nat.mul_comm 2 k, Nat.mul_assoc k 2] at q
  exact Nat.le_of_mul_le_mul_left q kpos

/-- Normalise by the number of copies. loss is the fraction of the target
pairs paid for by Hamming errors. residual covers the sign bias times log r. -/
theorem trade (info bits charge unseen loss residual : Rat)
    (bitsNonneg : 0 ≤ bits)
    (entropy : bits - info ≤ 4 + unseen * bits + 4 * charge)
    (bias : unseen * bits ≤ loss * bits + residual)
    (predict : loss ≤ 1/8) :
    (7/8)*bits ≤ info + 4*charge + 4 + residual := by
  have a := Rat.mul_le_mul_of_nonneg_right predict bitsNonneg
  grind

end LinearMatroid.ScanAdvice
