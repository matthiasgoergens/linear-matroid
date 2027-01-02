import LinearMatroid.DirectedProbe
import LinearMatroid.ChainProbe

/-! The mask of relevant rows is private. Each public search leaves a
small unresolved set. Visits and hits count over the whole run. -/
namespace LinearMatroid.MaskedRows
open DirectedProbe

theorem unresolved {k h visits w u : Nat} (pos : 0 < k)
    (trace : Trace k h visits 0 w) (record : 16^u ≤ w) :
    16*k*u ≤ 4*k*h + visits := by
  have b := budget pos trace
  rw [Nat.pow_zero, Nat.one_mul] at b
  have a := Nat.le_trans (Nat.pow_le_pow_left record (120*k)) b
  rw [show 16 = 2^4 by decide,← Nat.pow_mul,← Nat.pow_mul] at a
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  rw [Nat.mul_comm _ (120*k),Nat.mul_assoc 120,
    Nat.mul_comm h,Nat.mul_assoc 120 k h] at e
  rw [Nat.mul_assoc 16, Nat.mul_assoc 4]
  omega

/-- Charge one unit of private mass for each unresolved search.
The mass paid for tests settled on this visit never returns. -/
theorem path {k h visits w u paid m : Nat} (pos : 0 < k)
    (trace : Trace k h visits 0 w) (record : 16^u ≤ w)
    (charge : paid ≤ m+u) :
    16*k*paid ≤ 16*k*m + 4*k*h + visits := by
  have := unresolved pos trace record
  have b := Nat.mul_le_mul_left (16*k) charge
  rw [Nat.mul_add] at b
  omega

/-- Clear denominators for conditional active mass and sum the path budgets. -/
theorem visits (k h m worlds count paid : Nat)
    (heavy : count ≤ k*paid)
    (sum : 16*k*paid ≤ worlds*(16*k*m + 4*k*h) + count) :
    15*count ≤ worlds*(16*k*m + 4*k*h) := by
  rw [Nat.mul_assoc 16] at sum
  omega

end LinearMatroid.MaskedRows
