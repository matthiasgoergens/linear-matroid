import LinearMatroid.SignedJumps

/-! Counting nonzero errors after grouping, including cancellation. -/
namespace LinearMatroid.SparsePackets

def errors (v : List Int) := (v.map fun z => if z = 0 then 0 else 1).sum

theorem append (a b : List Int) : errors (a ++ b) = errors a + errors b := by
  simp [errors]

theorem zero (v : List Int) (h : errors v = 0) : v.sum = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [errors, List.map_cons, List.sum_cons] at h
    have ha : a = 0 := by split at h <;> omega
    have hv : errors v = 0 := by unfold errors; omega
    simp [ha, ih hv]

/-- The packets cover only a prefix of a compatible extension. -/
theorem inheritBound (P : List (List Int)) (tail : List Int) :
    errors (P.map List.sum) ≤ errors (P.flatten ++ tail) := by
  induction P with
  | nil => simp [errors]
  | cons v P ih =>
    have hv : (if v.sum = 0 then 0 else 1) ≤ errors v := by
      have := zero v
      split <;> omega
    rw [List.flatten_cons, List.append_assoc, append, List.map_cons]
    exact Nat.add_le_add hv ih

/-- A step at depth i divides expected pilot volume by at least
2^(i+2), after paying for both directions and packet subdivision. -/
theorem shrink (i n forward backward : Nat)
    (f : 2^(i+4) * forward ≤ 2*n)
    (b : 2^(i+4) * backward ≤ 2*n) :
    2^(i+2) * (forward+backward) ≤ n := by
  rw [show i+4 = i+2+2 by omega, Nat.pow_add, Nat.mul_assoc] at f b
  rw [Nat.mul_add]
  have m (x : Nat) : 2^(i+2) * (2^2 * x) = 4 * (2^(i+2)*x) := by
    rw [Nat.mul_left_comm]
  rw [m] at f b
  omega

def exponent (i : Nat) := i*(i+3)/2

theorem step (i : Nat) : exponent (i+1) = exponent i + i + 2 := by
  unfold exponent
  have h : (i+1)*(i+1+3) = i*(i+3)+2*i+4 := by grind
  omega

theorem cutoff (t : Nat) : t*t ≤ exponent (2*t) := by
  unfold exponent
  have h : 2*t*(2*t+3) = 4*(t*t)+6*t := by grind
  omega

end LinearMatroid.SparsePackets
