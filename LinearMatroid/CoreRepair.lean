import LinearMatroid.SquareRepair

namespace LinearMatroid.CoreRepair
open LinearMatroid.SquareRepair LinearMatroid.LocalOrder LinearMatroid.Freeze
variable {α : Type}

/-- Outsiders winning with the extra contractions stay winners.
Their removal from the second child partitions the bill exactly. -/
theorem partition (M : Rank α) (B U X : Mask α) (xs : List α) :
    let P := fun x t => X x ∧ corner M B U X x t
    let Q := fun x t => X x ∧ takeItem M (join B X) x t
    tally P xs + tally (fun x t => Q x t ∧ ¬ P x t) xs = tally Q xs := by
  intro P Q
  have sub (x t) (h : P x t) : Q x t := ⟨h.1, release M B U X x t h.2⟩
  have z := cancel P Q P Q xs sub sub
  omega

/-- The release filter sees at most d sampled losers among independent
rows, even if the rows do not span the ground set. -/
theorem losers (rows rank contracted picked out kept : Nat)
    (indep : rows ≤ rank)
    (basis : picked + out + contracted = rank)
    (split : kept + picked + contracted = rows) : kept ≤ out := by omega

/-- Sum charges over one monotone path of corners. The one-sided
bills a,b are nondecreasing. -/
theorem path (a b : Nat → Nat) (d : Nat → Nat)
    (step : ∀ j, d j + a j + b j ≤ a (j+1) + b (j+1)) (m : Nat) :
    ((List.range m).map d).sum + a 0 + b 0 ≤ a m + b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := step m
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

/-- All counts can be expected values in a common integer unit. -/
theorem core (s : Nat → Nat) (d : Nat)
    (step : ∀ i, 2*s (i+1) ≤ s i + 4*d) (t : Nat) :
    2^t * s t ≤ s 0 + 2^t * (4*d) ∧
    ((List.range t).map s).sum + 2*s t ≤ 2*s 0 + t*(4*d) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := step t
    have b := Nat.mul_le_mul_left (2^t) a
    rw [Nat.mul_add, ← Nat.mul_assoc] at b
    rw [Nat.pow_succ, Nat.mul_right_comm (2^t) 2 (4*d),Nat.succ_mul t (4*d),
        List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

/-- At outer depth j use t = floor(j/2) levels. Both the cost of
duplicating keys and the residual core are paid by geometric tails. -/
theorem schedule (j : Nat) :
    2^(j/2)*2^(j/2) ≤ 2^j ∧ 2^j ≤ 2*(2^(j/2)*2^(j/2)) := by
  rw [← Nat.pow_add, ← Nat.pow_succ']
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> omega

end LinearMatroid.CoreRepair

namespace LinearMatroid.CoreRepair

/-- Free rank = number of rows + a - b. A release charges the
increase in a. The excess is exactly the unused rank allowance. -/
theorem releaseBill (rows a b rank u d nextB v : Nat)
    (before : rank + b = rows + a)
    (after : rank + v + nextB = rows + u + (a+d))
    (bound : v ≤ u) :
    a + b + 2*d + (u-v) = (a+d) + nextB := by omega

/-- Restoration charges the increase in b and leaves the rank gain. -/
theorem restoreBill (rows a b rank d nextA v : Nat)
    (before : rank + b = rows + a)
    (after : rank + v + (b+d) = rows + nextA) :
    a + b + 2*d + v = nextA + (b+d) := by omega

theorem exactPath (total d spare : Nat → Nat)
    (step : ∀ i, total i + 2*d i + spare i = total (i+1)) (m : Nat) :
    total 0 + 2*((List.range m).map d).sum + ((List.range m).map spare).sum =
      total m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := step m
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega

end LinearMatroid.CoreRepair
