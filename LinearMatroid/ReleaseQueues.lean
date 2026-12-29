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

namespace LinearMatroid.ReleaseQueues

/-- If two marked positions differ in status, any sample between
them reveals a transition via its nearest marked neighbours. -/
theorem bracket (marked : Nat → Prop) (cut left right pivot : Nat)
    (lo : left ≤ cut) (hi : cut < right)
    (p : left ≤ pivot) (q : pivot < right)
    (l : marked left) (r : marked right)
    (gap : ∀ i, left < i → i < right → ¬ marked i) :
    (marked left ∧ left ≤ pivot ∧
      ∀ i, marked i → i ≤ pivot → i ≤ left) ∧
    (marked right ∧ pivot < right ∧
      ∀ i, marked i → pivot < i → right ≤ i) ∧ left ≤ cut ∧ cut < right := by
  refine ⟨⟨l,p,?_⟩,⟨r,q,?_⟩,lo,hi⟩
  · intro i m h
    exact Nat.le_of_not_lt fun a => gap i a (by omega) m
  · intro i m h
    exact Nat.le_of_not_lt fun a => gap i (by omega) a m

/-- A missed run of k positions after s independent draws. The
geometric tail sum below counts strings without normalisation. -/
theorem tailSum (len s : Nat) :
    (s+1) * ((List.range len).map (fun j => j^s)).sum ≤ len^(s+1) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_singleton,Nat.mul_add]
    suffices step : n^(s+1) + (s+1)*n^s ≤ (n+1)^(s+1) from
      Nat.le_trans (Nat.add_le_add_right ih _) step
    clear ih
    induction s with
    | zero => simp
    | succ s h =>
      have u := Nat.mul_le_mul_right (n+1) h
      rw [← Nat.pow_succ (n+1) (s+1)] at u
      apply Nat.le_trans _ u
      rw [Nat.pow_succ n (s+1),Nat.pow_succ n s]
      have := Nat.zero_le (s*n^s)
      grind

end LinearMatroid.ReleaseQueues
