import Std

/-! Random representative deadlines. Progress is measured in pairs
of rounds, then ordinary single rounds clear small remainders. -/
namespace LinearMatroid.NominationDeadline

/-- If a pair makes little progress, it is either shallow or paid. -/
theorem pairRun (p bad bill : Nat → Nat) (h limit : Nat)
    (mono : ∀ j, p (j+1) ≤ p j)
    (step : ∀ j, limit < p j →
      p (j+1) + h ≤ p j + h * bad j + bill j)
    (n : Nat) (large : limit < p n) :
    p n + h * n ≤ p 0 + h * ((List.range n).map bad).sum +
      ((List.range n).map bill).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have big := Nat.lt_of_lt_of_le large (mono n)
    specialize ih big
    have := step n big
    rw [List.range_succ,List.map_append,List.sum_append,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.mul_add,Nat.mul_succ]
    omega

theorem deadline (k h s r mid initial faults finish bad : Nat)
    (count : bad ≤ 2*s)
    (endStep : r ≤ mid - s + finish)
    (large : s < mid → mid + h * (2*s) ≤ k + initial + h * bad + faults) :
    r ≤ (k - h*s) + initial + faults + finish + (if s < bad then k else 0) := by
  by_cases small : mid ≤ s
  · omega
  specialize large (by omega)
  by_cases few : bad ≤ s
  · have := Nat.mul_le_mul_left h few
    rw [show h*(2*s) = h*s+h*s by rw [Nat.two_mul,Nat.mul_add]] at large
    omega
  have := Nat.mul_le_mul_left h count
  split <;> omega

/-- On each history, sum over equally likely next draws. Marking
a shallow step multiplies the exponential potential by four. -/
theorem momentStep (mass shallow : Nat) (rare : 16*shallow ≤ mass) :
    4 * (mass - shallow + 4*shallow) ≤ 5 * mass := by omega

/-- Two steps per unit of s. The squared growth factor (5/4)^2
is at most two, and s shallow steps would multiply mass by 4^s. -/
theorem rareTail (s total exceptional moment : Nat)
    (markov : exceptional * 4^s ≤ moment)
    (growth : 4^(2*s) * moment ≤ 5^(2*s) * total) :
    2^s * exceptional ≤ total := by
  rw [Nat.pow_mul,Nat.pow_mul] at growth
  have h1 : (4^2)^s * (exceptional * 4^s) ≤ (5^2)^s * total :=
    Nat.le_trans (Nat.mul_le_mul_left _ markov) growth
  rw [Nat.mul_comm exceptional,← Nat.mul_assoc,← Nat.mul_pow] at h1
  have h2 : ((5^2)*2)^s ≤ ((4^2)*4)^s := Nat.pow_le_pow_left (by decide) _
  have h3 := Nat.le_trans (Nat.mul_le_mul_right exceptional h2) h1
  rw [Nat.mul_pow,Nat.mul_assoc] at h3
  exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))

end LinearMatroid.NominationDeadline
