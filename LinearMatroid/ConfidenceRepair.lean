import LinearMatroid.RepairFrontier

/-! Correcting product predictions in growing prefixes.
All fee and mass inequalities allow common integer scaling. -/
namespace LinearMatroid.ConfidenceRepair
open RepairFrontier

/-- A label with weight 2^j is exposed to at most one repair
at each height up to j. -/
theorem tailFee (j : Nat) :
    ((List.range (j+1)).map (fun i => 2^i)).sum + 1 = 2*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Nat.pow_succ]
    omega

/-- Scale reciprocals are at least geometrically decreasing.
Clear denominators with the largest scale in the sum. -/
theorem massFee (j k : Nat) (f : Nat → Nat) (dec : ∀ i, 2*f (i+1) ≤ f i) :
    ((List.range k).map (fun i => f (j+i))).sum ≤ 2*f j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have eq : (fun i => f (j+i)) ∘ Nat.succ = fun i => f (j+1+i) := by
      funext i
      simp [Nat.add_right_comm, Nat.add_assoc]
    rw [eq,Nat.add_zero]
    have := dec j
    specialize ih (j+1)
    omega

theorem scaleGrowth (j : Nat) : 2*scale j ≤ scale (j+1) := by
  rw [scale]
  apply Nat.mul_le_mul_right
  rw [scale_eq]
  exact Nat.le_self_pow (by simp) _

/-- Scanning growing prefixes of sizes m at most twice the
prefix at the first height h of the batch. The preceding batch
ended at p, at most half the new size. -/
theorem stage {L h m k q : Nat} (b : Bill L h m k q)
    (p start tail : Nat) (prev : 2*p ≤ m) (cover : m ≤ 2*start)
    (err : k ≤ 2*tail) :
    scale h*q + 4*scale h*p ≤
    4*scale h*m + 2*L*start + 48*scale h*L*2^h*tail := by
  have bill := estimate b
  have a := Nat.mul_le_mul_left (scale h) prev
  have c := Nat.mul_le_mul_left L cover
  have d := Nat.mul_le_mul_left (scale h*L)
    (Nat.mul_le_mul (show fee h ≤ 24*2^h by have := fee_eq h; omega) err)
  grind

end LinearMatroid.ConfidenceRepair
