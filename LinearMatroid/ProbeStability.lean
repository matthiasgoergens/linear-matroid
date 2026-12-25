import LinearMatroid.HardSplits

/-! Local algebra for independent synthetic priorities under an ordered split.
We use rational scores here. The integral over continuous priorities and the
extremal-prior argument are in PROBE_STABILITY.md. -/
namespace LinearMatroid.ProbeStability

/-- Matched exchanges from an optimum to another basis. Each lost
label either lies close to its critical score, or pays at least δ. -/
structure Pair where
  old : Rat
  new : Rat
  threshold : Rat

def paid (d : Rat) (p : Pair) := if p.old < p.threshold + d then (0 : Rat) else 1

theorem charge (d : Rat) (xs : List Pair)
    (ok : ∀ p ∈ xs, p.new ≤ p.threshold ∧ p.threshold ≤ p.old) :
    d * (xs.map (paid d)).sum ≤
      (xs.map Pair.old).sum - (xs.map Pair.new).sum := by
  induction xs with
  | nil => simp; grind
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ok p (by simp)
    specialize ih (fun q h => ok q (by simp [h]))
    have t : d * paid d p ≤ p.old - p.new := by
      unfold paid
      split <;> grind
    simp only [List.map_cons,List.sum_cons]
    grind

/-- A unit-bounded reward per label can gain at most two per lost
winner. Multiplying the score by k with kδ=2 pays for all nonclose
losses, even when the challenger depends on the realised scores. -/
theorem penalise (k d close far best other exact candidate : Rat)
    (pos : 0 ≤ k) (scale : k*d = 2)
    (gap : d*far ≤ best-other)
    (lip : candidate ≤ exact+2*(close+far)) :
    k*other+candidate ≤ k*best+exact+2*close := by
  have := Rat.mul_nonneg pos (show 0 ≤ best-other-d*far by grind)
  have eq : k*(d*far) = 2*far := by grind
  grind

/-- If the two joint objectives and the leading score have similar
values before and after a split, the remaining payoff does too. -/
theorem recover (k best subBest full subFull exact subExact err subErr : Rat)
    (p : k*best+exact ≤ full)
    (q : full ≤ k*best+exact+err)
    (a : k*subBest+subExact ≤ subFull)
    (b : subFull ≤ k*subBest+subExact+subErr) :
    full-subFull-k*(best-subBest)-err ≤ exact-subExact ∧
    exact-subExact ≤ full-subFull-k*(best-subBest)+subErr := by grind

/-- Changing previous answers changes scores only on affected
coordinates. Compare the split optimum at the original scores. -/
theorem couple (global localOpt actualLocal oldLocal h : Rat)
    (a : localOpt ≤ actualLocal+h)
    (b : actualLocal ≤ oldLocal+h) :
    global-oldLocal ≤ global-localOpt+2*h := by grind

/-- At the mean threshold scale, the utility gap controls the square
of the expected number of changed winners. -/
theorem energy (n density lost close gap d : Rat)
    (lo : 0 ≤ d) (scale : 2*n*density*d = lost)
    (margin : close ≤ n*density*d)
    (pay : d*(lost-close) ≤ gap)
    (size : 0 ≤ n*density) :
    lost*lost ≤ 4*n*density*gap := by
  have b := Rat.mul_nonneg lo (show 0 ≤ lost-2*close by grind)
  have c := Rat.mul_nonneg size (show 0 ≤ 2*gap-d*lost by grind)
  have e : (2*n*density*d)*lost = lost*lost := by rw [scale]
  grind

end LinearMatroid.ProbeStability
