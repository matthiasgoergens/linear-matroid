import Std

/-! Scale calculations for the arbitrary multiplicity variant of key flood. -/
namespace LinearMatroid.PacketRate

private theorem expBound (d : Nat) (big : 4 ≤ d) : 2*d+4 ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 4 ≤ d
    · rw [Nat.pow_succ]
      have := ih h
      omega
    · have : d = 3 := by omega
      subst d; decide

/-- If the child was not sorted, the grandchild size is at most the
logarithmic size l of the parent. h denotes ceil(log₂ l). -/
theorem twoSteps (c l h child next : Nat) (pos : 1 ≤ c)
    (lower : 2^(h-1) ≤ l) (small : child ≤ c+h)
    (active : 16*c < child) (cap : next ≤ 2^c * child) : next ≤ l := by
  have a := expBound (h-1-c) (by omega)
  have b : child ≤ 2^(h-1-c) := by omega
  have z := Nat.mul_le_mul_left (2^c) b
  rw [← Nat.pow_add, show c+(h-1-c) = h-1 by omega] at z
  omega

/-- A geometric thinning pays a quadratic logarithm at every level.
The tail after one step fits inside the same reserve. -/
def reserve (a : Nat) := 2*a*a + 4*a + 6

theorem oneStep (a : Nat) :
    2*(a*a) + reserve (a+1) = 2 * reserve a := by
  unfold reserve
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

theorem thinning (a depth : Nat) :
    ((List.range depth).map (fun i => 2^(depth-i) * ((a+i)*(a+i)))).sum ≤
      2^depth * reserve a := by
  induction depth generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Nat.add_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,
      show ∀ i, a+i.succ = a.succ+i by intros; omega]
    have h := Nat.mul_le_mul_left (2^n) (Nat.le_of_eq (oneStep a))
    rw [Nat.mul_add,← Nat.mul_assoc (2^n) 2,← Nat.pow_succ,← Nat.mul_assoc (2^n) 2,← Nat.pow_succ] at h
    exact Nat.le_trans (Nat.add_le_add_left (ih (a+1)) _) h

end LinearMatroid.PacketRate
