import LinearMatroid.RowProbes

/-! Dual descriptions of a price prefix, by ranks on frozen rows
or by selection on the projected winner sets. -/
namespace LinearMatroid.ReleaseQueues
open LocalOrder

/-- One group at one cut. Counts refer to a fixed freeze C.
The last condition says a seen frozen loser forces saturation. -/
structure Block where
  size : Nat
  wins : Nat
  frozen : Nat
  old : Nat
  oldWins : Nat
  cap : wins ≤ size
  sub : frozen ≤ size
  seenSub : old ≤ frozen
  oldSub : oldWins ≤ old
  winSub : oldWins ≤ wins
  saturated : oldWins = old ∨ wins = size

def quota (b : Block) := min (b.frozen - b.old) (b.size - b.wins)
def selected (b : Block) := min (b.size - b.frozen) (b.wins - b.oldWins)

theorem balance (b : Block) :
    b.frozen + selected b = b.wins + quota b := by
  cases b
  unfold selected quota
  simp only
  omega

theorem sumBalance (bs : List Block) :
    (bs.map Block.frozen).sum + (bs.map selected).sum =
    (bs.map Block.wins).sum + (bs.map quota).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := balance b
    simp only [List.map_cons,List.sum_cons]
    omega

/-- At any actual prefix t (listed backwards), the two laws
are equivalent. No split or greedy optimality assumption on M. -/
theorem rankIffSelection {α : Type} (M : Rank α) (C A : Mask α)
    (t : List α) (bs : List Block)
    (indep : M.r C = (bs.map Block.frozen).sum)
    (cover : M.r (seen A t) = (bs.map Block.wins).sum) :
    M.r (pool C A t) = M.r (seen A t) + (bs.map quota).sum ↔
      tally (pick M C A) t = (bs.map selected).sum := by
  have := sumBalance bs
  have := total M C A t
  omega

/-- Saturation itself follows from the release law by freezing
just one seen loser. Its group would otherwise lose no slot. -/
theorem forceFull (size wins others after : Nat)
    (cap : wins ≤ size)
    (seen : 1 + after = wins + others)
    (law : after = min (size-1) wins + others) : wins = size := by
  omega

end LinearMatroid.ReleaseQueues
