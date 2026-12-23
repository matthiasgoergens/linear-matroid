import Std

/-! Uniform pivot analysis in the comparison model. An outcome t counts
the strictly lighter labels, from zero to n-1. We bound the sum of the
remaining incidence budgets over all n equally likely outcomes. -/
namespace LinearMatroid.PivotDepth

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun t => f (t+1))

theorem last (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total.eq_2 f n, Nat.add_assoc]

private theorem shift (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i + 1) :
    total n f = total n g + n := by
  induction n generalizing f g with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total.eq_2 g n, h 0 (by omega),
        ih _ (fun t => g (t+1)) (fun i hi => h _ (by omega))]
    omega

def loss (n t : Nat) := min t (n-t)

theorem triangle (n : Nat) :
    total (n+2) (loss (n+2)) = total n (loss n) + (n+1) := by
  rw [total, shift (n+1) _ (loss n), last]
  · simp [loss]
  · intro i hi; unfold loss; omega

theorem enough (n : Nat) : n*(n-1) ≤ 4 * total n (loss n) := by
  match n with
  | 0 | 1 => simp
  | n+2 =>
    have h := enough n
    have b : n*n ≤ n*(n-1) + n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    rw [triangle, show n+2-1 = n+1 by omega, Nat.add_mul, Nat.mul_succ n n,
        Nat.mul_add 2]
    omega

/-- The root survives on at most one side. All other incidences together
can only be lost. Here high and low count surviving root incidences. -/
theorem drop (n t high low rest other : Nat)
    (ht : t ≤ n) (hh : high ≤ n-t) (hl : low ≤ t)
    (one : high = 0 ∨ low = 0) (h : rest ≤ other) :
    high + low + rest + loss n t ≤ n + other := by
  unfold loss; omega

private theorem charge (n m : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i + g i ≤ m) :
    total n f + total n g ≤ n*m := by
  induction n generalizing f g with
  | zero => simp [total]
  | succ n ih =>
    have a := h 0 (by omega)
    have b := ih (fun t => f (t+1)) (fun t => g (t+1)) (fun i hi => h _ (by omega))
    rw [total, total.eq_2 g n, Nat.succ_mul]
    omega

/-- Pay n-1 comparisons and allocate four credits per remaining
incidence. Divide both sides by n for the conditional expectation. -/
theorem pivot_budget (n mass : Nat) (remaining : Nat → Nat)
    (h : ∀ t, t < n → remaining t + loss n t ≤ mass) :
    n*(n-1) + 4 * total n remaining ≤ 4 * (n*mass) := by
  have := enough n
  have := charge n mass remaining (loss n) h
  omega

end LinearMatroid.PivotDepth
