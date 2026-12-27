import LinearMatroid.CoreRepair

/-! Finite charges for uneven batches. All rates are scaled integers. -/
namespace LinearMatroid.LocalCoreBill

/-- A leaf rank never exceeds the starting rank. The second branch
contracts only winners, and the first contracts an independent subset. -/
theorem childRank (parent removed child : Nat)
    (eq : removed + child = parent) : child ≤ parent := by omega

/-- The total rank presented to the batched leaf solver. -/
theorem leaves (s : Nat → Nat) (d r t : Nat)
    (step : ∀ i, 2*s (i+1) ≤ s i + 4*d)
    (rank : r ≤ s t + d) :
    2^t * r ≤ s 0 + 2^t * (5*d) := by
  have a := (CoreRepair.core s d step t).1
  have b := Nat.mul_le_mul_left (2^t) rank
  rw [Nat.mul_add] at b
  rw [show 5*d = 4*d + d by omega, Nat.mul_add]
  omega

/-- One charge for ordinary solves per step and a discounted charge
for leaf ranks. The expensive undiscounted term uses only fresh gains. -/
theorem bill (s : Nat → Nat) (d r t B : Nat)
    (step : ∀ i, 2*s (i+1) ≤ s i + 4*d)
    (rank : r ≤ s t + d) (depth : t ≤ B) :
    2^t * (((List.range t).map s).sum + B*r) ≤
      2^t * (2*s 0 + 9*(B*d)) + B*s 0 := by
  have a := (CoreRepair.core s d step t).2
  have e := Nat.mul_le_mul_right (4*d) depth
  have c : ((List.range t).map s).sum ≤ 2*s 0 + 4*(B*d) := by
    rw [Nat.mul_left_comm B 4] at e
    omega
  have f := Nat.mul_le_mul_left (2^t) c
  have g := Nat.mul_le_mul_left B (leaves s d r t step rank)
  rw [Nat.mul_add B, Nat.mul_left_comm B (2^t), Nat.mul_left_comm B (2^t),
    Nat.mul_left_comm B 5] at g
  rw [Nat.mul_add, show 9*(B*d) = 4*(B*d) + 5*(B*d) by omega,
      ← Nat.add_assoc (2*s 0), Nat.mul_add (2^t) (_ + _)]
  omega

/-- One row, both arrows, any subset of steps dispatched to cores. -/
theorem gains (total d spare charged : Nat → Nat) (k m : Nat)
    (step : ∀ i, total i + 2*d i + spare i = total (i+1))
    (cap : total m ≤ 2*k) (sub : ∀ i, charged i ≤ d i) :
    ((List.range m).map charged).sum ≤ k := by
  have a := CoreRepair.exactPath total d spare step m
  have b : ((List.range m).map charged).sum ≤ ((List.range m).map d).sum := by
    clear a cap
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil]
      exact Nat.add_le_add ih (sub m)
  omega

end LinearMatroid.LocalCoreBill
