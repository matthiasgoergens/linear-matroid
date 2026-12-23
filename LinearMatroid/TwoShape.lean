import LinearMatroid.TwoMass
import LinearMatroid.TwoWalk
import LinearMatroid.TwoEightPick

/-! Even programs with arbitrarily many empty operations produce small samples.
A bound on batch count alone would miss empty subtrees. We charge every fork
to batches emitted below it, including the final reserve for the next fork. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

private def joins : Tree → Nat
  | .nil => 0
  | .join s t => joins s + joins t + 1
  | .batch t _ _ _ => joins t

private theorem count_nodes (s : Tree) :
    mass s = n s + cost s + 2*joins s + 1 := by
  induction s <;> simp only [mass,n,ids,List.length_append,List.length_nil,cost,joins] at * <;> omega

private def Dense (s : Tree) := joins s + 1 ≤ cost s

private theorem terminal_dense (w : Weight) (s : Tree) : Dense (packTerminal w s) := by
  simp [Dense,packTerminal,Packing.arrangeLocal,isolate,joins,cost]

private theorem path_dense (w : Weight) {s : Tree} (u : Wrap) (h : Dense s) :
    Dense (packPath w s u) := by
  unfold packPath
  split
  · exact h
  · exact terminal_dense _ _
  · let p := Packing.sides w u
    let q := Packing.compact w (size s) p.1 p.2.1 p.2.2
    change Dense (Packing.put w (.join s (Packing.arrangeLocal w q.1)) q.2)
    simp only [Dense,q,Packing.compact,PathProof.short,Packing.put,Packing.arrangeLocal,
      isolate,joins,cost] at *
    omega

private theorem close_dense (le : Oracle) {b : Buffer} (h : Dense b.base) :
    Dense (close le b).val := path_dense _ _ h

private theorem extend_dense (le : Oracle) {b : Buffer} (t : Tree) (k j : Nat)
    (h : Dense b.base) : Dense (extend le b t k j).base := by
  unfold extend trim
  split
  · exact h
  · apply close_dense
    exact h

private theorem walk_dense (le : Oracle) {s : Tree} (bin : Binary s) (big : block < n s) :
    Dense (walk le s).base := by
  induction bin with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j _ ih =>
    rw [walk]
    exact extend_dense _ _ _ _ (ih (by simpa [n,ids] using big))
  | @join s t _ _ ia ib =>
    have eq : n (.join s t) = n s + n t := by simp [n,ids]
    rw [walk]
    split
    · exact terminal_dense _ _
    · split
      · split
        · have a := close_dense le (ia (by omega))
          have b := close_dense le (ib (by omega))
          simp only [Dense,fork,joins,cost] at *
          omega
        · exact extend_dense _ _ _ _ (ia (by omega))
      · exact extend_dense _ _ _ _ (ib (by omega))

theorem walk_mass (le : Oracle) {s : Tree} (bin : Binary s) (big : block < n s) :
    mass (walk le s).base ≤ n (walk le s).base + 3*cost (walk le s).base := by
  have h := walk_dense le bin big
  unfold Dense at h
  rw [count_nodes]
  omega

variable {s : Tree} {le : Oracle} {w : Weight}

private theorem batch_dense (le : Oracle) (big : block < n s) :
    Dense (batch le s).val := by
  obtain ⟨bin,e,_⟩ := binarize_spec s
  exact close_dense le (walk_dense le bin (by simpa [n,e] using big))

theorem batch_mass (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) : mass (batch le s).val ≤ 2*n s := by
  have h := batch_dense le big
  obtain ⟨_,p,b,_⟩ := batch_spec nd r inj big
  have eq : n (batch le s).val = n s := p.length_eq
  unfold Dense at h
  rw [count_nodes]
  omega

private theorem sample_nodes (s : Tree) :
    mass (Eight.prepare s).1 = n (Eight.prepare s).1 + 4*cost s + 2*joins s + 1 := by
  induction s <;>
    simp only [Eight.prepare,Eight.trimmed,Eight.fresh,mass,n,ids,List.length_nil,
      List.length_append,cost,joins] at * <;> omega

/-- Number of constructors beyond the label occurrences in the batched
tree and in its sample. These bounds need no hypotheses on priorities. -/
theorem batch_structure (le : Oracle) (big : block < n s) :
    let p := (batch le s).val
    mass p ≤ n p + 3*cost p ∧
    mass (Eight.pick p).1 ≤ n (Eight.pick p).1 + 6*cost p := by
  have h := batch_dense le big
  unfold Dense at h
  simp only [Eight.pick,Eight.sampleData,sample_nodes]
  rw [count_nodes (batch le s).val]
  omega

/-- The entire sample, counting even empty constructors, fits inside the
original label budget. This avoids multiplying structural size at every level. -/
theorem sample_mass_le (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) : mass (Eight.pick (batch le s).val).1 ≤ n s := by
  have h := batch_dense le big
  obtain ⟨sort,p,b,_⟩ := batch_spec nd r inj big
  have hi := (Eight.prepare_spec _ (p.nodup_iff.mpr nd) sort).high
  have eq := p.length_eq
  unfold Dense at h
  simp only [Eight.pick,Eight.sampleData,sample_nodes,n] at *
  omega

end LinearMatroid.Two.Direct
