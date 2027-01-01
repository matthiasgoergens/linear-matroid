import LinearMatroid.TailVotes
namespace LinearMatroid.BucketDots

/-- Exactly one red gain for each dot whose column is beyond the
current blue prefix. -/
theorem redGain (a b rankBefore rankAfter oldDots newDots cross : Nat)
    (left : rankBefore + oldDots = a+b)
    (right : rankAfter + newDots = b+b)
    (partition : newDots + cross + a = oldDots + b) :
    rankAfter = rankBefore + cross := by omega

/-- Before key i or just after its red copy, count the suffix of
the red phase that could still be absent. -/
theorem bridge (i b g through current rank phase : Nat)
    (gain : rank ≤ i+g) (hit : phase = b+through)
    (suffix : phase+i ≤ current+b) :
    rank-current ≤ g-through := by omega

/-- The tail proof can use the local bound at both prefixes. -/
theorem exceptional (t cost before red both a b : Nat)
    (step : red ≤ before + 1) (priority : red < both → before < red)
    (full : before ≤ a + (cost - t)) (half : red ≤ b + (cost - t))
    (bound : a ≤ before)
    (bad : a < before ∨ (a = b ∧ b < both)) :
    t < cost := by
  by_cases p : red < both
  · have := priority p
    omega
  · omega

/-- The comparison at a bucket maximum separates both scans. -/
theorem boundary (anchor outsider : Nat) (cheap dear : Prop)
    (left : outsider < anchor → cheap) (right : anchor < outsider → dear)
    (strict : anchor ≠ outsider) : cheap ∨ dear := by
  rcases Nat.lt_or_gt_of_ne strict with h|h
  · exact Or.inr (right h)
  · exact Or.inl (left h)

end LinearMatroid.BucketDots
