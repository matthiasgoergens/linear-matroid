import LinearMatroid.DuelRace

/-! Accounting for batching many duels. Unmatched centres are retired
together with a single representative. Failed pairs retain both entries. -/
namespace LinearMatroid.DuelBatch

theorem round_size (active pairs unmatched failures next : Nat)
    (partition : active = 2*pairs + unmatched)
    (accept : 2*failures ≤ pairs) (retain : next = pairs + failures) :
    4*next ≤ 3*active := by omega

/-- Sum charges with a shrinking shared sample and increasing local budget.
Use the unrounded budgets, absorbing ceilings into a constant factor. -/
def budget (shared localCost : Rat) := 5*shared + 16*localCost

theorem amortise (shared localCost : Rat) :
    shared + localCost + budget (4*shared/5) (15*localCost/16) =
      budget shared localCost := by
  unfold budget
  grind

/-- No independence is required between pairs. Count failure incidences
over a finite uniform space of trials. -/
theorem retry (pairs trials rejected incidences : Nat)
    (nonempty : 0 < pairs)
    (perPair : 4*incidences ≤ pairs*trials)
    (perTrial : rejected*pairs ≤ 2*incidences) :
    2*rejected ≤ trials := by
  apply Nat.le_of_mul_le_mul_right _ nonempty
  rw [Nat.mul_assoc,Nat.mul_comm trials]
  omega

/-- Retiring a close cluster once, then choosing any remaining finalist
after the second tournament. The numbers are distances in basis space. -/
theorem loss (k original saved final : Nat)
    (hit : original ≤ k) (cluster : saved ≤ original + 2*k)
    (last : final ≤ saved + 2*(3*k)) : final ≤ 9*k := by omega

/-- Sufficient progress for the bucket sampler. While fewer than 2h−1
buckets have been hit, a fresh uniform bucket among 4h is new with
probability at least half. -/
theorem buckets (h seen : Nat) (active : seen < 2*h-1) :
    4*h ≤ 2*(4*h-seen) := by omega

end LinearMatroid.DuelBatch
