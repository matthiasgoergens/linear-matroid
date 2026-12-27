import Std

/-! Sampled centers with disjoint witness bundles. A retained draw can
record d edges, even if another draw names the very same center. -/
namespace LinearMatroid.CapacityMenu
variable {α : Type}

/-- Every disjoint bundle is masked, or contains a row ignored by
the expert, or still supplies a positive threshold test. The record
is local to each bundle. -/
theorem outstanding (d : Nat) (bundles : List (List α)) (ignored positive : List α)
    (masked : Nat) (nd : bundles.flatten.Nodup)
    (valid : ∀ s ∈ bundles, s.length = d+1)
    (live : ∀ s ∈ bundles, ∃ record : List α, record.length ≤ d ∧
      s ⊆ record ++ (ignored ++ positive))
    (total hits : Nat) (retained : hits ≤ masked + bundles.length)
    (enough : total + masked + ignored.length ≤ hits) :
    total ≤ positive.length := by
  suffices bundles.length ≤ (ignored ++ positive).length by
    rw [List.length_append] at this
    omega
  have aux (xs : List (List α)) (sub : xs ⊆ bundles) :
      ∃ ys : List α, ys.Sublist xs.flatten ∧ ys ⊆ ignored ++ positive ∧
        ys.length = xs.length := by
    induction xs with
    | nil => exact ⟨[], by simp⟩
    | cons s xs ih =>
      have h := sub (show s ∈ s :: xs by simp)
      obtain ⟨r, hr, cover⟩ := live s h
      have sno : s.Nodup := by
        obtain ⟨l, u, eq⟩ := List.append_of_mem h
        rw [eq, List.flatten_append, List.flatten_cons] at nd
        exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
      have hit : ∃ x ∈ s, x ∈ ignored ++ positive := by
        apply Classical.byContradiction
        intro no
        have sizes := sno.length_le_of_subset (l₂ := r) (by
          intro x hx
          have := List.mem_append.mp (cover hx)
          exact this.resolve_right (fun h' => no ⟨x, hx, h'⟩))
        have := valid s h
        omega
      obtain ⟨x, hx, hu⟩ := hit
      obtain ⟨ys, hys, hu', len⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      have one : [x].Sublist s := by simpa using hx
      exact ⟨x :: ys, by simpa using one.append hys, by simp [hu, hu'], by simp [len]⟩
  obtain ⟨ys, hs, hy, e⟩ := aux bundles (by simp)
  exact e ▸ (nd.sublist hs).length_le_of_subset hy

/-- A direction with too many bad centers still yields a fresh witness
after every earlier success has used d+1 rows. -/
theorem fresh (d k bad budget slack used failures n : Nat)
    (small : used ≤ (d+1)*k)
    (violates : (d+1)*((d+1)*k) + budget + slack < bad)
    (deletion : bad ≤ (d+1)*used + (n-failures)) :
    budget + slack < n-failures := by
  have := Nat.mul_le_mul_left (d+1) small
  omega

/-- Total weight is scaled by four after each successful probe.
Each marked state has at most two children of relative weight 1/4. -/
theorem probe (total marked next : Nat) (sub : marked ≤ total)
    (update : next ≤ 4*(total-marked) + 2*marked) :
    next + 2*marked ≤ 4*total := by omega

/-- Averaging saved states. Compare the spend to the lower bound
on positive rows of each bad state. All terms use a common scale. -/
theorem average (k n gap badMass rounds spend tau error : Rat)
    (enough : gap*k*badMass ≤ n*(spend + tau*rounds))
    (charge : n*spend ≤ error*(gap*k)*rounds/2)
    (resolution : n*tau ≤ error*(gap*k)/2)
    (pos : 0 < gap*k) (hr : 0 ≤ rounds) :
    badMass ≤ error*rounds := by
  have := Rat.mul_le_mul_of_nonneg_right resolution hr
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos pos (show 0 < badMass-error*rounds by grind)
  grind

end LinearMatroid.CapacityMenu
