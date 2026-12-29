import LinearMatroid.DirectGaps
import LinearMatroid.LocalRecord

namespace LinearMatroid.GridDeficit
open LocalOrder
variable {α : Type}

/-- The local tests use one piece and one contracted set per label.
Each omitted predecessor must be spanned by the contracted set and
the local predecessors. If local ranks add up, all bits lift together. -/
theorem allBits (M : Rank α) (C U : α → Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (count : M.r allItems ≤ tally (fun x t => pick M (C x) (U x) x t) xs)
    (span : ∀ x t, (∃ a, xs = a ++ x::t) → ∀ y ∈ t, ¬ U x y →
      M.r (add y (pool (C x) (U x) t)) ≤ M.r (pool (C x) (U x) t)) :
    ∀ x t, (∃ a, xs = a ++ x::t) →
      (pick M (C x) (U x) x t ↔ takeItem M allItems x t) := by
  have g := greedy_rank M allItems xs
  rw [show seen (allItems (α := α)) xs = allItems by
        funext x; simp [seen,full,allItems]] at g
  apply exact_at (P := fun x t => pick M (C x) (U x) x t) (Q := takeItem M allItems)
  · intro x t pos win
    exact StarGaps.nominate M (C x) (U x) allItems x t
      (fun _ _ => trivial) win (fun y hy _ => span x t pos y hy)
  · omega

/-- Force the reference bits at the cover in both problems.
Agreement off the cover after forcing bounds the original Hamming loss. -/
theorem cover (actual localLoss globalLoss localSpill globalSpill z : Nat)
    (same : actual ≤ z + localSpill + globalSpill)
    (ls : localSpill ≤ localLoss) (gs : globalSpill ≤ globalLoss)
    (lc : localLoss ≤ z) (gc : globalLoss ≤ z) :
    actual ≤ 3*z := by omega

/-- The simulation of a global predictor on independent ordered slices
gives lower bounds for each component. Variance adds exactly. -/
theorem refine (whole parts w v n d : Rat)
    (sim : parts ≤ whole) (independent : w = v) :
    d*n - (whole - w/1000) ≤ d*n - (parts - v/1000) := by grind

/-- Normalised bills after averaging over all comparisons. All old or
terminal pieces and small fresh pieces pay the common margin. -/
theorem transfer (big margin small m z best paid spill : Rat)
    (positive : 0 ≤ margin) (nonneg : 0 ≤ z)
    (omissions : m ≤ 2*small)
    (exceptions : 16*z ≤ margin*m)
    (witness : big + margin*small ≤ best)
    (errors : spill ≤ 3*z)
    (compression : best ≤ paid + 1001/1000*spill) :
    big + margin*small/2 ≤ paid := by
  have := Rat.mul_le_mul_of_nonneg_left omissions positive
  grind

/-- Refining a partition can increase its deficit. Discarded pieces
and small components must be budgeted separately. -/
theorem hidden (original big small lost d : Rat)
    (refined : original ≤ big + small + lost)
    (smallCost : small ≤ d) : original ≤ big + d + lost := by grind

/-- Any overlapping interval of no greater length is contained in
the selected interval expanded by its length on each side. -/
theorem triple (lo hi a b x : Nat) (meet : a < hi ∧ lo < b)
    (short : b - a ≤ hi - lo) (inside : a ≤ x ∧ x < b) :
    lo ≤ x + (hi - lo) ∧ x < hi + (hi - lo) := by omega

/-- The union bound here is over the selected disjoint intervals,
with no logarithmic factor for the number of possible lengths. -/
theorem simultaneous (bad volume eps score budget : Rat)
    (pos : 0 ≤ eps) (covered : bad ≤ 3 * volume)
    (cost : eps * volume ≤ score) (cap : score ≤ budget) :
    eps * bad ≤ 3 * budget := by
  have := Rat.mul_le_mul_of_nonneg_left covered pos
  grind

end LinearMatroid.GridDeficit
