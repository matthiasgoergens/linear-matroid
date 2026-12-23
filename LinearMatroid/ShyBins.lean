import LinearMatroid.ShySize

namespace LinearMatroid.Shy

/-- Count samples in the lightest c positions. The first sampled rank
is in 1..4 and congruent to the deletion count k modulo four. -/
def binSamples (k c : Nat) := (c + (3*k)%4)/4

theorem bin_sample_iff (k c j : Nat) :
    j < binSamples k c ↔ 4 - (3*k)%4 + 4*j ≤ c := by
  unfold binSamples
  omega

theorem bin_size (k g : Nat) :
    binSamples k (k+g) = (k+3)/4 + g/4 := by
  unfold binSamples
  omega

/-- Both subtractions truncate at zero. -/
theorem bin_scaled {q p : Nat} (h : 4*p ≤ q) (k c : Nat) :
    4*(p + binSamples k c - (k+3)/4) ≤ q+c-k := by
  unfold binSamples
  omega

/-- The heaviest u positions contain this many samples. -/
theorem bin_heavy (k g u : Nat) (h : u ≤ k+g) :
    binSamples k (k+g) - binSamples k (k+g-u) = packets (g%4) u := by
  unfold binSamples packets
  omega

/-- The residue lost when sampling growth cancels the offset in the lift. -/
theorem bin_credit (g u z : Nat) (h : z ≤ packets (g%4) u) :
    4*z + g%4 ≤ u + 3 := by
  unfold packets at h
  omega

end LinearMatroid.Shy
