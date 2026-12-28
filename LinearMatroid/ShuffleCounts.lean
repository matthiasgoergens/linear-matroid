import Std

/-! Local estimates for arbitrary sibling permutations. -/
namespace LinearMatroid.ShuffleCounts

/-- Moving the small groups to the end increases all earlier counts
and decreases all postponed counts. Each total discrepancy equals
the gain on the earlier side. -/
theorem forecast (before after lightOld lightNew volume : Nat)
    (rank : before + lightOld = after + lightNew)
    (mono : before ≤ after) (cap : lightOld ≤ volume) :
    (after-before) + (lightOld-lightNew) ≤ 2*volume := by omega

/-- When the light half is postponed we can charge the next light
half without charging the largest key. -/
theorem charge (k : Nat) (h : 3 ≤ k) :
    k ≤ 6 * ((k-k/2)/2) := by omega

/-- A step of even-position compaction drops at most one
old weight from the prefix estimate, never overestimating. -/
theorem compact (a b c w realCount err : Nat)
    (parity : c = 2*(c/2) ∨ c = 2*(c/2)+1)
    (merge : a+b = w*c)
    (low : a+b ≤ realCount) (high : realCount ≤ a+b+err) :
    (2*w)*(c/2) ≤ realCount ∧ realCount ≤ (2*w)*(c/2)+err+w := by
  have eq : (2*w)*(c/2) = w*(2*(c/2)) := by
    rw [Nat.mul_comm 2 w, Nat.mul_assoc]
  rw [eq]
  rcases parity with h|h
  · have := congrArg (w * ·) h
    omega
  · have hm := congrArg (w * ·) h
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega

/-- A weighted median of the summary has many original labels on
each side, including itself. Here low and through are the actual
strict and weak prefix sizes, respectively. -/
theorem median (n low through estLow estThrough : Nat)
    (left : 2*estLow ≤ n) (right : n ≤ 2*estThrough)
    (approx : 4*low ≤ 4*estLow + n) (under : estThrough ≤ through) :
    n ≤ 4*(n-low) ∧ n ≤ 4*through := by omega

/-- If the selected block covers at least a quarter of the interval,
deleting fewer than a sixteenth cannot move its median outside
the range of the remaining labels. -/
theorem robust (size block side deleted : Nat)
    (big : size ≤ 4*block) (central : block ≤ 4*side)
    (sparse : 16*deleted < size) : deleted < side := by omega

/-- A key between two clean members of its packet preserves the
relative order with another such key. -/
theorem compare (x y left right : Nat)
    (hi : x ≤ left) (lo : right ≤ y) (order : left < right) : x < y := by omega

end LinearMatroid.ShuffleCounts
