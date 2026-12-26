import Std

/-! The kth sampled position after inserting further unmarked items.
P(i) is k times the harmonic sum from k through i-1 in units U. -/
namespace LinearMatroid.SamplePotential

def mass (m : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => (m+1) * mass (m+1) h

/-- v of the m+1 insertion positions shift the kth mark. -/
def bill (P : Nat → Nat) (m v : Nat) : Nat → Nat
  | 0 => P v
  | h+1 => v * bill P (m+1) (v+1) h + (m+1-v) * bill P (m+1) v h

theorem drift (P : Nat → Nat) (K : Nat)
    (m v h : Nat) (hv : v ≤ m)
    (step : ∀ i, v ≤ i → i ≤ m+h → i * P (i+1) = i * P i + K) :
    bill P m v h + mass m h * P (m+1) =
      mass m h * (P v + P (m+h+1)) := by
  induction h generalizing m v with
  | zero => simp [bill, mass]
  | succ h ih =>
    have a := ih (m+1) (v+1) (by omega) (fun i hi hj => step i (by omega) (by omega))
    have b := ih (m+1) v (by omega) (fun i hi hj => step i hi (by omega))
    have e := step v (by omega) (by omega)
    have f := step (m+1) (by omega) (by omega)
    have g := Nat.sub_add_cancel (show v ≤ m+1 by omega)
    rw [bill, mass, show m+h.succ+1 = m+1+h+1 by omega]
    grind

theorem split (P : Nat → Nat) (U k s h : Nat) (hk : 0 < k) (hs : k ≤ s)
    (base : P k = 0)
    (step : ∀ i, k ≤ i → i ≤ s+h → i * P (i+1) = i * P i + k*U) :
    mass s h * P (s+h) ≤ bill P s k h + mass s h * (P s + U) := by
  have d := drift P (k*U) s k h hs step
  rw [base, Nat.zero_add] at d
  have t := step s hs (by omega)
  have le : P (s+1) ≤ P s + U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    rw [Nat.mul_add, t]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right U hs) _
  have up : P (s+h) ≤ P (s+h+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s+h by omega)
    rw [step (s+h) (by omega) (by omega)]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ up)
    (d ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

end LinearMatroid.SamplePotential
