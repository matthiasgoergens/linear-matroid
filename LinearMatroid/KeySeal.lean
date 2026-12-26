import LinearMatroid.Seal
import LinearMatroid.CoreRepair

/-! A grouped prediction and its use in a repeated-key repair bootstrap.
Costs can be scaled to integral units. -/
namespace LinearMatroid.KeySeal

/-- One key can have both incoming and outgoing exchanges. Split it
into two successive roles. The gap after the trigger contains both. -/
theorem roles (x y close price : Nat)
    (a : x ≤ close) (b : close ≤ price) (c : price < y) :
    2*x+1 ≤ 2*close+2 ∧ 2*close+2 ≤ 2*price+2 ∧ 2*price+2 < 2*y+1 := by
  omega

/-- Counts alone identify a unique minimiser when the primary cost
factors through them. Ties then need only the fixed secondary costs. -/
theorem decode {α β : Type} (counts : α → β) (cost : β → Nat)
    (tie : α → Nat) (opt candidate : α)
    (unique : ∀ b, b ≠ opt → cost (counts opt) + tie opt < cost (counts b) + tie b)
    (same : counts candidate = counts opt) (cheap : tie candidate ≤ tie opt) :
    candidate = opt := by
  refine Classical.byContradiction fun h => ?_
  have := unique candidate h
  rw [same] at this
  omega

/-- Missing one occurrence costs two bits. Sum the cover and trigger
charges over the whole recursion before translating to occurrences. -/
theorem grouped (M scale slots keys volume z triggers miss : Nat)
    (slotsBound : M*slots ≤ M*keys + volume)
    (exceptional : scale * (z + triggers) ≤ slots)
    (loss : miss ≤ M * (z + triggers)) :
    scale * (2*miss) ≤ 2 * (M*keys + volume) := by
  have h := Nat.mul_le_mul_left scale loss
  rw [Nat.mul_left_comm] at h
  rw [Nat.mul_left_comm]
  have := Nat.mul_le_mul_left M exceptional
  omega

/-- Amortise s^5 per group of at most s^8 occurrences, then repair
with price P per wrong occurrence bit. Normalised constant units. -/
theorem dense (s P slots keys volume err : Nat) (sp : P ≤ s) (pos : 1 ≤ s)
    (pack : s^8 * slots ≤ s^8 * keys + volume)
    (pred : s^2 * err ≤ s^8 * keys + volume) :
    s * (s^5 * slots + keys + P*err) ≤ 3 * (s^8 * keys + volume) := by
  have a : s^6 * slots ≤ s^8 * keys + volume :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide : 6 ≤ 8))) pack
  have b : s*keys ≤ s^8 * keys := Nat.mul_le_mul_right _ (by
    simpa using Nat.pow_le_pow_right pos (show 1 ≤ 8 by decide))
  have c := Nat.mul_le_mul_left s (Nat.mul_le_mul_right err sp)
  rw [← Nat.mul_assoc s s, ← Nat.pow_two] at c
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc s (s^5), ← Nat.pow_succ', show Nat.succ 5 = 6 from rfl]
  omega

/-- Increase s by a factor of two every sixteen fair thinnings.
The first inequality pays for the key term and the second for errors. -/
theorem schedule (j : Nat) :
    (2^(j/16) : Nat)^8 * 2^(j/16) ≤ 2^j ∧
    2^j < (2^(j/16) : Nat)^16 * 2^16 := by
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
  constructor
  · apply Nat.pow_le_pow_right (by decide); omega
  · apply Nat.pow_lt_pow_right (by decide); omega

/-- Aggregate the recursive calls after thinning the leaves. -/
theorem contraction (P scale n k u v : Nat)
    (pos : 2 ≤ P) (budget : 4*scale ≤ P)
    (keys : 4*scale*P^8*u ≤ n+k) (errors : v ≤ scale*k) :
    2*(scale*P^8*u + v) ≤ n + P*k := by
  have double := Nat.mul_le_mul_right k pos
  have := Nat.mul_le_mul_right k budget
  simp only [Nat.mul_assoc] at *
  omega

/-- Replacing the fallback repeatedly halves its excess rate. -/
theorem boost (r c : Nat → Nat) (base : Nat)
    (step : ∀ i, 2*r (i+1) ≤ r i + 2*base)
    (cost : ∀ i, c i ≤ r i) (h : Nat) :
    2^h * c h ≤ r 0 + 2^h * (2*base) := by
  have aux (j : Nat) : 2^j*r j ≤ r 0 + 2^j*(2*base) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := Nat.mul_le_mul_left (2^j) (step j)
      rw [Nat.mul_add, ← Nat.mul_assoc] at this
      rw [Nat.pow_succ, Nat.mul_right_comm (2^j) 2 (2*base)]
      omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ (cost h)) (aux h)

end LinearMatroid.KeySeal
