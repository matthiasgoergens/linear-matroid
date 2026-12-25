import LinearMatroid.InterleavedPackets

namespace LinearMatroid.PacketSpan

/-- If i opens earlier but appears later in a terminal, the first
terminal appearance of j is in the full span of i. -/
theorem inversion (startI startJ localI localJ endI : Nat)
    (order : startI < startJ) (after : startJ ≤ localJ)
    (rev : localJ < localI) (cap : localI ≤ endI) :
    startI < localJ ∧ localJ < endI := by omega

/-- Several restricted spans for one original packet. Count their
lengths using the positions in each restriction, not full positions. -/
theorem span {α : Type} (lo hi : Nat) (rank : α → Nat)
    (parts : List (List α)) (uniq : (parts.flatMap id).Nodup)
    (inside : ∀ x ∈ parts.flatMap id, lo ≤ rank x ∧ rank x ≤ hi)
    (inj : ∀ x y, rank x = rank y → x = y) :
    (parts.map List.length).sum ≤ hi+1-lo := by
  have nodup : ((parts.flatMap id).map rank).Nodup :=
    uniq.map rank (fun x y ne eq => ne (inj x y eq))
  have sub : ∀ z ∈ (parts.flatMap id).map rank, z ∈ List.range' lo (hi+1-lo) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := inside x hx
    simp [List.mem_range']
    refine ⟨rank x - lo, ?_⟩
    omega
  have h := List.Nodup.length_le_of_subset nodup sub
  rw [List.length_map,List.length_range',List.length_flatMap] at h
  simpa using h

/-- Encode the closest external edge per packet. The extremal
cross-packet exchange at the chosen endpoint is at least as close. -/
theorem exactGap {α : Type} (allowed : α → α → Prop) (p : α → Nat)
    (x y z : α) (xy : allowed x y) (xz : allowed x z)
    (later : ∀ j, allowed x j → p x < p j)
    (best : ∀ j, allowed x j → p z ≤ p j)
    (near : ∀ j, allowed x j → p y - p x ≤ p j - p x) :
    p z - p x = p y - p x ∧ p x < p z := by
  have := best y xy
  have := near z xz
  have := later z xz
  omega

end LinearMatroid.PacketSpan
