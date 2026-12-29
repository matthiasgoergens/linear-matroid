import LinearMatroid.CleanPosterior

namespace LinearMatroid.SplitCredit

/-- D is the deficit at one node, next the expected sum after cleanup.
The payoff is for a policy selected before seeing the outcomes.
Cost is expressed in units of the comparison rate. -/
theorem cleanup (D next q drop cost err : Rat)
    (pay : 8*q/100 + drop/1000 ≥ 2*cost + 4*err)
    (compose : 1735*q/10000 + drop/1000 + next ≤ D + cost + 2*err)
    (q0 : 0 ≤ q) :
    next + 9*q/100 + cost + 2*err ≤ D := by grind

/-- A cheap prediction on even a small batch rules out stopping. -/
theorem predict (m drop cost err : Rat)
    (live : 0 < m) (cheap : cost ≤ m/200) (accurate : err ≤ m/64)
    (spill : -err ≤ drop)
    (stopped : 8*m/100 + drop/1000 ≤ 2*cost + 4*err) : False := by grind

/-- Combine one split and the children's cleanups. -/
theorem step (D pieces next loss q cost err : Rat)
    (split : pieces ≤ D + 1001*loss/1000)
    (paid : next + 9*q/100 + cost + 2*err ≤ pieces) :
    next + 9*q/100 + cost + 2*err ≤ D + 1001*loss/1000 := by grind

structure Bill where
  fixed : Rat
  cost : Rat
  wrong : Rat
  split : Rat

def Bill.net (b : Bill) :=
  9*b.fixed/100 + b.cost + 2*b.wrong - 1001*b.split/1000

/-- Conditional node inequalities are averaged before recording each level.
There is no multiplier on the previous deficit. -/
inductive Chain : Rat → List Bill → Rat → Prop where
  | nil (D) : Chain D [] D
  | cons {D A B xs} (b : Bill) (h : A + b.net ≤ D)
      (rest : Chain A xs B) : Chain D (b::xs) B

theorem telescope {D B : Rat} {xs : List Bill} (h : Chain D xs B) :
    B + (xs.map Bill.net).sum ≤ D := by
  induction h with
  | nil => simp; grind
  | cons b h _ ih =>
    simp only [List.map_cons,List.sum_cons]
    grind

theorem finish (D B q cost err loss : Rat)
    (bound : B + 9*q/100 + cost + 2*err - 1001*loss/1000 ≤ D)
    (nn : 0 ≤ B ∧ 0 ≤ q ∧ 0 ≤ cost ∧ 0 ≤ err) :
    B + cost + 2*err + loss ≤ D + 2001*loss/1000 ∧
      9*q/100 ≤ D + 1001*loss/1000 := by grind

/-- The loss here is errors plus comparisons/(20R).
Cost already denotes comparisons divided by R. -/
theorem arbitrary (n fixed drop cost err loss : Rat)
    (paid : 2*cost + 4*err ≤ 8*fixed/100 + drop/1000)
    (once : fixed ≤ n) (variance : drop ≤ n/4 + loss)
    (budget : loss ≤ 13*n/100) (nn : 0 ≤ cost ∧ 0 ≤ err) :
    loss + 2*err ≤ 17019*n/100000 ∧
    cost ≤ 4019*n/100000 ∧
    loss + 2*err + cost/20 ≤ 1722*n/10000 := by grind

end LinearMatroid.SplitCredit
