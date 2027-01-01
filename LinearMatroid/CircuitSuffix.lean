import Std

/-! A strong circuit meeting a fresh suffix of paired clusters propagates
across it. The argument is identical for both choices of direction. -/
namespace LinearMatroid.CircuitSuffix

/-- A cluster has two keys. At either end of an untouched edge the
marginal vanishes only when the circuit uses at least three of four. -/
structure Trace (n : Nat) where
  count : Nat → Nat
  cap : ∀ i, i < 2*n → count i ≤ 2
  edge : ∀ i, i+1 < 2*n → 0 < count i + count (i+1) →
    3 ≤ count i + count (i+1)
  hit : ∃ i, i < 2*n ∧ 0 < count i

theorem spread {n : Nat} (c : Trace n) (i : Nat) (hi : i < 2*n) :
    0 < c.count i := by
  obtain ⟨j, hj, seed⟩ := c.hit
  have backward (k : Nat) (hk : k ≤ j) : 0 < c.count (j-k) := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      have h := ih (by omega)
      have a := c.edge (j-(k+1)) (by omega)
      rw [show j-(k+1)+1 = j-k by omega] at a
      have b := c.cap (j-k) (by omega)
      omega
  have z := backward j (by omega)
  rw [Nat.sub_self] at z
  induction i with
  | zero => exact z
  | succ k ih =>
    have h := ih (by omega)
    have a := c.edge k hi (by omega)
    have b := c.cap k (by omega)
    omega

def mass {n : Nat} (c : Trace n) : Nat → Nat
  | 0 => 0
  | b+1 => mass c b + (c.count (2*b) + c.count (2*b+1))

theorem block {n : Nat} (c : Trace n) (b : Nat) (hb : b < n) :
    3 ≤ c.count (2*b) + c.count (2*b+1) := by
  have h := spread c (2*b) (by omega)
  exact c.edge _ (by omega) (by omega)

theorem volume {n : Nat} (c : Trace n) (b : Nat) (hb : b ≤ n) :
    3*b ≤ mass c b := by
  induction b with
  | zero => simp [mass]
  | succ b ih =>
    have h := block c b hb
    have t := ih (by omega)
    rw [mass]
    omega

/-- Only two labels in the leading block can lack the priority
that beats every later rejection candidate. -/
theorem first {n : Nat} (c : Trace n) (index : Nat) (hi : index < n)
    (latest : 0 < index → c.count 0 + c.count 1 ≤ 2) :
    index = 0 := by
  have h := block c 0 (by omega)
  simp at h
  by_cases x : 0 < index
  · have := latest x
    omega
  · omega

/-- Count just the calls first visiting each new block. -/
inductive Visits : Nat → Nat → Nat → Prop
  | stop (n : Nat) : Visits n 0 0
  | next {n t w cost : Nat} (c : Trace (n+1)) (charge : mass c (n+1) ≤ cost)
      (tail : Visits n t w) : Visits (n+1) (t+1) (cost+w)

theorem quadratic {n t w : Nat} (run : Visits n t w) :
    t ≤ n ∧ 3*t*(2*n+1) ≤ 2*w + 3*t*t := by
  induction run with
  | stop => simp
  | @next n t w cost c charge tail ih =>
    have h := volume c (n+1) (by omega)
    grind

end LinearMatroid.CircuitSuffix
