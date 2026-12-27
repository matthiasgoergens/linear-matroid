import LinearMatroid.Nomination
import LinearMatroid.HardSplits

/-! Degree reduction and accounting for replay from sparse views. -/
namespace LinearMatroid.ViewReplay

theorem initial (h w : Nat → Nat) (d budget : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 3*h j + budget) :
    w d ≤ 4^d * (3*h 0 + budget) := by
  have bound (i : Nat) (le : i ≤ d) : 3*h i + budget ≤ 4^i * (3*h 0 + budget) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

/-- Coding the reports by each view. Multiplicities are summed over
views. The drop can be negative. -/
theorem drop (m volume hits k cost H privateSum decrease : Rat)
    (code : privateSum + m*hits ≤ m*(k*volume) + cost)
    (entropy : m*volume ≤ H + cost)
    (ledger : (k-1)*H ≤ privateSum + decrease)
    (many : 1 ≤ k) :
    m*hits ≤ m*volume + k*cost + decrease := by
  have := Rat.mul_nonneg (show 0 ≤ k-1 by grind)
    (show 0 ≤ H+cost-m*volume by grind)
  grind

/-- V is total volume, F is summed certified progress and D the
nomination amplification factor. All hypotheses are homogeneous. -/
theorem volume (V F D overhead missing : Rat)
    (classification : V ≤ missing + 5*D*F + overhead)
    (covered : 4*missing ≤ V)
    (small : 4*overhead ≤ V) : V ≤ 10*D*F := by
  grind

end LinearMatroid.ViewReplay
