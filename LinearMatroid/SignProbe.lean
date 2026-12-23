import Std

/-!
An abstract tree of fresh sign probes. Every read has two equally likely
outcomes. One outcome spends a unit of rank and the other preserves it.
Old bits and free computation between probes are suppressed.
-/
namespace LinearMatroid

inductive Probe : Nat → Type where
  | done {b} : Probe b
  | read {b} : Probe b → Probe (b+1) → Probe (b+1)

namespace Probe
variable {b : Nat}

/-- The subtree below a successful probe may finish with unused rank. -/
def height {b : Nat} : Probe b → Nat
  | done => 0
  | read yes no => max yes.height no.height + 1

/-- Total fresh reads over 2^h strings of fair bits, for h at least height. -/
def total {b : Nat} : (h : Nat) → Probe b → Nat
  | 0, _ => 0
  | _+1, done => 0
  | h+1, read yes no => 2^(h+1) + total h yes + total h no

theorem mean_reads (p : Probe b) (h : Nat) (fits : p.height ≤ h) :
    total h p ≤ 2*b * 2^h := by
  induction p generalizing h with
  | done => cases h <;> simp [total]
  | @read b yes no ihy ihn =>
    cases h with
    | zero => simp [height] at fits
    | succ h =>
      simp only [height, Nat.succ_le_succ_iff] at fits
      have y := ihy h (by omega)
      have n := ihn h (by omega)
      simp only [total, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_mul,
        ← Nat.mul_assoc] at y n ⊢
      omega
end Probe

/-- Scaled totals over the input cube. R counts revealed signs, D certified
statuses and F the symmetric difference from the negative set.
Two possible signs per unread item account for the factor two on F. -/
theorem reveal_growth {R D F B next : Nat}
    (cert : D ≤ R + 2*F) (reads : next ≤ R + 2*(B + D)) :
    next + B + 2*F ≤ 3*(R + B + 2*F) := by omega

theorem iter_growth (a : Nat → Nat) (step : ∀ t, a (t+1) ≤ 3 * a t)
    (t : Nat) : a t ≤ 3^t * a 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^t), Nat.mul_assoc]
    exact Nat.le_trans (step t) (Nat.mul_le_mul_left _ ih)

end LinearMatroid
