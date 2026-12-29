import LinearMatroid.CleanPosterior

/-! The clean leaf is chosen before sampling the public table. Compare
unnormalised positive leaf rewards and internal masses separately. -/
namespace LinearMatroid.TableCutoff

/-- Costs include the comparison price. The exceptional mass is paid on
the original scale before dividing by the retained probability. -/
theorem cleanup (removed paid exceptional oldCost capped reward : Rat)
    (cap : reward ≤ capped + oldCost)
    (record : capped ≤ oldCost + 3 * exceptional)
    (fast : 4 * oldCost ≤ paid)
    (optimal : 35 * removed + 10000 * paid ≤ 10000 * reward) :
    35 * removed + 5000 * paid ≤ 30000 * exceptional := by grind

/-- The timeout event has mass at most oldCost / size. On those
paths throwing away the terminal decision loses at most size. -/
theorem timeout (size mass oldCost loss : Rat)
    (nonneg : 0 ≤ mass)
    (markov : size * mass ≤ oldCost)
    (perPath : loss ≤ size) : loss * mass ≤ oldCost := by
  have := Rat.mul_nonneg (show 0 ≤ size - loss by grind) nonneg
  grind

/-- Movement is nonnegative. Forcing changes at most one other bit
per wrong report, even if the guessed mask is infeasible. -/
theorem stop (q wrong spill move paid : Rat)
    (safe : spill ≤ wrong) (pos : 0 ≤ move)
    (bound : 170 * q + move ≤ 1000 * (paid + wrong + spill) + spill) :
    170 * q ≤ 1000 * paid + 2001 * wrong := by grind

/-- Rounding probabilities and passing to the slightly cheaper payoff
q - 12e. On a profitable leaf the prior reward is still positive. -/
theorem robust (q old new : Rat)
    (pos : 0 ≤ q) (close : old ≤ new + q / 100000)
    (profit : 12 * new ≤ q) :
    166 * (q - 12 * new) ≤ 170 * q - 2001 * old := by grind

/-- Binary comparison tree with potentially different costs on two laws.
Leaves marked small are assigned zero reward under both laws. -/
inductive Charge : Rat → Rat → Rat → Rat → Prop where
  | stop (p q : Rat) (h : q ≤ 2*p) : Charge p q 0 0
  | ask {p q u v c d e f : Rat} (m n : Rat) (h : m ≤ 2*n)
      (l : Charge p q c d) (r : Charge u v e f) :
      Charge (p+u) (q+v) (m+c+e) (n+d+f)

theorem transfer {p q c d : Rat} (t : Charge p q c d) :
    q ≤ 2*p ∧ c ≤ 2*d := by
  induction t with
  | stop => grind
  | ask => grind

/-- If a random input reaches a small leaf except with probability bad,
then its comparison count is large in mean. Short leaves have total
probability at most rare by the binary leaf count. -/
theorem expected (cost depth short bad : Rat) (d : 0 ≤ depth)
    (paths : depth * (1 - short - bad) ≤ cost)
    (rare : short ≤ bad) : depth * (1 - 2*bad) ≤ cost := by
  have := Rat.mul_nonneg d (show 0 ≤ bad - short by grind)
  grind

end LinearMatroid.TableCutoff
