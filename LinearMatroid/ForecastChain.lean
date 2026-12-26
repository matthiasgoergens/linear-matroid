import Std

/-! Turning a causal message into a comparison guarantee.
See FORECAST_CHAIN.md. -/
namespace LinearMatroid.ForecastChain

/-- A run between two spill marks, possibly at the end.
The accumulator is reset when the next gap would overflow. -/
def sweep (F W : Nat) : List Nat → Nat → List Bool
  | [], _ => []
  | x::xs, a =>
    if W < F*(a+x) then true :: sweep F W xs 0
    else false :: sweep F W xs (a+x)

theorem count (F W : Nat) (xs : List Nat) (a : Nat) :
    (sweep F W xs a).count true * (W+1) ≤ F*(a+xs.sum) := by
  induction xs generalizing a with
  | nil => simp [sweep]
  | cons x xs ih =>
    rw [sweep,List.sum_cons]
    split
    · rename_i h
      rw [List.count_cons_self,Nat.add_mul,Nat.one_mul,← Nat.add_assoc a,Nat.mul_add F (a+x)]
      have t := ih 0
      rw [Nat.zero_add] at t
      omega
    · simpa [Nat.add_assoc] using ih (a+x)

/-- Every unmarked consecutive run has low weight, even with a
nonzero starting accumulator. -/
theorem run (F W : Nat) (xs ys : List Nat) (a : Nat)
    (ha : F*a ≤ W)
    (miss : true ∉ (sweep F W (xs ++ ys) a).take xs.length) :
    F*(a+xs.sum) ≤ W := by
  induction xs generalizing a with
  | nil => simpa using ha
  | cons x xs ih =>
    rw [List.cons_append,sweep] at miss
    split at miss
    · simp at miss
    · rename_i h
      rw [List.sum_cons,← Nat.add_assoc]
      apply ih _ (Nat.le_of_not_gt h)
      simpa using miss

/-- Slot immediately before a predicted rank, including when it
is itself an internal pivot of the actual run. -/
theorem gap (left right z : Nat) (lo : left < z) (hi : z < right)
    (pivots : List Nat) :
    ((pivots.filter (· ≤ left)).length ≤ (pivots.filter (· < z)).length) ∧
    ((pivots.filter (· < z)).length ≤ (pivots.filter (· < right)).length) := by
  induction pivots with
  | nil => simp
  | cons v vs ih =>
    simp only [List.filter_cons]
    split <;> split <;> split <;> simp_all <;> omega

/-- A marked prediction in an omitted slot is boosted, whether
or not the record will be useful at any later time. -/
inductive Ledger (b : Nat) : Nat → Nat → Nat → Nat → Prop
  | start (W : Nat) : Ledger b W 0 0 W
  | step {W n h w} (prev : Ledger b W n h w) (u : Nat) (hit : Bool)
      (light : 2^b * u ≤ w) :
      Ledger b W (n+1) (h + if hit then 1 else 0) (w + (2^b-1)*u)

theorem limit {b W n h w C : Nat} (p : Ledger b W n h w)
    (initial : W ≤ 2^C) (survives : (2^b)^h ≤ w) : b*h ≤ n+C := by
  have cap : w ≤ 2^(n+C) := by
    clear survives
    induction p with
    | start => simpa using initial
    | @step n h w _ u hit light ih =>
      have le := Nat.mul_le_mul_right u (Nat.sub_le (2^b) 1)
      rw [Nat.add_right_comm,Nat.pow_succ]
      omega
  rw [← Nat.pow_mul] at survives
  exact Nat.le_of_not_gt fun gt =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) gt) (Nat.le_trans survives cap)

end LinearMatroid.ForecastChain
