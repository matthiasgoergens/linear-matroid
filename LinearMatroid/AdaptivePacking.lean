import Std

/-! Counting the test mass caught by a matching selected *after*
sampling. All counts are unnormalised. -/
namespace LinearMatroid.AdaptivePacking

/-- The number of length-t strings of tests avoiding a pair hit by
a of the m choices. -/
def misses (m a : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => (m-a) * misses m a t

theorem missPow (m a t : Nat) : misses m a t = (m-a)^t := by
  induction t with
  | zero => simp [misses]
  | succ t ih => simp [misses, ih, Nat.pow_succ, Nat.mul_comm]

/-- A row represents one pair. The second entry counts sample strings
on which that pair is chosen by the eventual matching. -/
structure Row where
  hits : Nat
  chosen : Nat

def total (xs : List Row) (f : Row → Nat) := (xs.map f).sum

/-- At most threshold h per matched pair, plus a tail bounded by
total tester mass times the number of strings missing a heavy pair. -/
theorem charge (xs : List Row) (m t h : Nat)
    (ok : ∀ x ∈ xs, x.chosen ≤ misses m x.hits t) :
    total xs (fun x => x.hits*x.chosen) ≤
    h * total xs Row.chosen + (m-h)^t * total xs Row.hits := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have prev := ih fun z hz => ok z (by simp [hz])
    have one : x.hits*x.chosen ≤ h*x.chosen + (m-h)^t*x.hits := by
      by_cases small : x.hits ≤ h
      · exact Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_add_right _ _)
      · have bound := ok x (by simp)
        rw [missPow] at bound
        have p : x.chosen ≤ (m-h)^t := Nat.le_trans bound
          (Nat.pow_le_pow_left (by omega) t)
        rw [Nat.mul_comm x.hits]
        exact Nat.le_trans (Nat.mul_le_mul_right _ p) (Nat.le_add_left _ _)
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at prev ⊢
    omega

theorem bound (xs : List Row) (m t h n d : Nat)
    (ok : ∀ x ∈ xs, x.chosen ≤ misses m x.hits t)
    (size : total xs Row.chosen ≤ n*m^t)
    (budget : total xs Row.hits ≤ m*n*d) :
    total xs (fun x => x.hits*x.chosen) ≤
      h*(n*m^t) + (m-h)^t*(m*n*d) :=
  Nat.le_trans (charge xs m t h ok)
    (Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.mul_le_mul_left _ budget))

end LinearMatroid.AdaptivePacking
