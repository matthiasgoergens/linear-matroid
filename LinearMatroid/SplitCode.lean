import LinearMatroid.ContactForest

namespace LinearMatroid.SplitCode

/-- Read a binary suffix in base four, in units of n. -/
def suffix (n : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then n * 4^bs.length else 0) + suffix n bs

theorem span (n : Nat) (bs : List Bool) :
    3 * suffix n bs + n ≤ n * 4^bs.length := by
  induction bs with
  | nil => simp [suffix]
  | cons b bs ih =>
    simp only [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, suffix]
    split <;> omega

/-- At a fixed depth, a within-prefix edge is cheaper than
any edge crossing prefixes. The rank offset on the crossing
edge is strictly positive. -/
theorem separation (n t delta : Nat) (a b : List Bool)
    (ha : a.length = t) (hb : b.length = t) (hd : delta < n) :
    suffix n a + delta + suffix n b < n * 4^t + 1 := by
  have h := span n a
  have k := span n b
  rw [ha] at h
  rw [hb] at k
  cases t with
  | zero => simp only [Nat.pow_zero, Nat.mul_one] at *; omega
  | succ t =>
    have g := Nat.mul_le_mul_left n (Nat.one_le_pow t 4 (by decide))
    simp only [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_one] at *
    omega

variable {α : Type}

/-- A root bit and edge disagreements determine every bit in
a connected component. -/
theorem propagate (E : α → α → Prop) (r : α) (f g : α → Bool)
    (connected : ∀ P : α → Prop, P r → (∀ x y, P x → E x y → P y) → ∀ x, P x)
    (root : f r = g r)
    (flips : ∀ x y, E x y → (f x = f y ↔ g x = g y)) : f = g := by
  funext x
  apply connected (fun a => f a = g a) root _ x
  intro a b eq edge
  have h := flips a b edge
  rw [eq] at h
  revert h
  cases g a <;> cases f b <;> cases g b <;> simp

/-- For one deviation bucket, continuing candidates vote by majority
and stopped candidates divide their mass among at least two buckets.
All weights are expressed in common integer units. -/
theorem half (leave stay stopped share other : Nat)
    (majority : leave ≤ stay) (ambiguous : 2*share ≤ stopped) :
    2*(leave + share) ≤ leave + stay + stopped + other := by omega

/-- Multiplicative accounting avoids rounding a logarithm at each step.
A step with b median misses and d deviations can be paid for twice
from the same mass ratio. -/
theorem account (w v b d : Nat) (miss : 2^b*v ≤ w) (dev : 2^d*v ≤ w) :
    2^(b+d)*(v*v) ≤ w*w := by
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul miss dev

end LinearMatroid.SplitCode
