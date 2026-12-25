import LinearMatroid.HiddenPackets

namespace LinearMatroid.InterleavedPackets

def gap (a b : Nat) := a-b + (b-a)

/-- At an occurrence of packet i, the largest first-appearance
index reached is at most i+w. This remains a window of width w
in every restriction to a subsequence of labels. -/
theorem window (i top next w : Nat)
    (atItem : top ≤ i + w) (seen : next ≤ top+1) (advance : i ≤ next) :
    next - i ≤ w+1 := by omega

/-- For two occurrences, orient by actual order rather than packet
index. The intervening first appearances give a lower distance bound. -/
theorem distance (i j a b positions w : Nat)
    (first : i ≤ a) (last : a ≤ i+w) (second : j ≤ b)
    (early : a ≤ b) (num : b-a ≤ positions) (cap : b ≤ j+w) :
    gap i j ≤ positions+w := by
  unfold gap
  omega

/-- The latest incoming packet is no further than the original
neighbour plus the overlap allowance. -/
theorem latest (i j p w : Nat)
    (later : j ≤ p) (cap : p ≤ i+w) :
    gap i p ≤ max (gap i j) w := by
  unfold gap
  omega

theorem earliest (i j p w : Nat)
    (sooner : p ≤ j) (cap : i ≤ p+w) :
    gap i p ≤ max (gap i j) w := by
  unfold gap
  omega

/-- In the terminal product code, fixing the internal orders on
fragments leaves only a choice of interleaving. This is the
pointwise cancellation for one original packet. -/
theorem cancel (total fragments missing header entropy surprise : Rat)
    (bound : total ≤ entropy + header + missing)
    (shuffle : missing ≤ total - fragments)
    (prob : surprise ≤ fragments + header) :
    surprise - entropy ≤ 2*header := by grind

end LinearMatroid.InterleavedPackets
