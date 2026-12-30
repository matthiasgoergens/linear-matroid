import LinearMatroid.FaceFlow

/-! Prefix budgets for orientation-independent transfers. -/
namespace LinearMatroid.PairSlack
open FaceFlow

/-- Two opposite feasible outcomes force two-sided prefix control. -/
theorem reflected (u x y : Rat) (symm : x+y = 2*u)
    (cap : x ≤ u+1) (rev : y ≤ u+1) :
    u-1 ≤ x ∧ x ≤ u+1 := by grind

/-- After the first donor level every recipient with capacity is
reachable. Bound the Hall surplus of this run by the cost of one
level and the two prefix errors. -/
theorem run (g early otherCost first allDonors chosen allRecipients x y u v : Rat)
    (before : early = 0) (start : otherCost ≥ 0) (level : first ≤ g)
    (later : chosen ≤ allDonors)
    (caps : allDonors-allRecipients = (y-x)-(v-u))
    (low : u-1 ≤ x) (high : y ≤ v+1) :
    early+first+chosen-(otherCost+allRecipients) ≤ g+2 := by grind

/-- A transfer toward a later level never increases a prefix. -/
theorem later (x cap amount : Rat) (h : x ≤ cap) (pos : 0 ≤ amount)
    (src dst : Prop) [Decidable src] [Decidable dst] (nested : dst → src) :
    x - (if src then amount else 0) + (if dst then amount else 0) ≤ cap := by
  split <;> split <;> grind

end LinearMatroid.PairSlack
