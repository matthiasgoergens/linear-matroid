import LinearMatroid.TwoShape
import LinearMatroid.TwoDelete

/-! Count batches independently of the query budget. When both recursive
calls use the batched tree, the number of constructors as well as the
number of labels decreases geometrically. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

private theorem terminal_count (w : Weight) (s : Tree) : cost (packTerminal w s) = 3 := by
  simp [packTerminal,Packing.arrangeLocal,isolate,cost]

private theorem path_count (w : Weight) (s : Tree) (u : Wrap) :
    cost (packPath w s u) ≤ cost s + 6 := by
  unfold packPath
  split
  · omega
  · rw [terminal_count]; omega
  · simp only [packGeneral,Packing.compact,PathProof.short,Packing.put,
      Packing.arrangeLocal,isolate,cost]
    omega

private theorem close_count (le : Oracle) (b : Buffer) :
    cost (close le b).val ≤ cost b.base + 6 := path_count _ _ _

/-- Each completed child holds six batches in reserve for its parent.
A fork closes both children and inherits the remaining twelve. -/
private def Reserve (b : Buffer) (k : Nat) :=
  4096*(cost b.base+12) + 15*(labels b.path).length ≤ 15*k

private theorem extend_count (le : Oracle) {b : Buffer} {x : Nat}
    (t : Tree) (k j : Nat) (h : Reserve b x) :
    Reserve (extend le b t k j) (x+n t) := by
  let d : Buffer := ⟨b.base,.step b.path t k j,b.calls⟩
  have a : Reserve d (x+n t) := by
    simp only [Reserve,d,labels,List.length_append,n] at *
    omega
  change Reserve (trim le d) _
  rw [trim]
  split
  · exact a
  next large =>
    have c := close_count le d
    simp only [Reserve,labels,List.length_nil,block] at a large ⊢
    omega

private theorem walk_count (le : Oracle) {s : Tree} (bin : Binary s) (big : block < n s) :
    Reserve (walk le s) (n s) := by
  induction bin with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j _ ih =>
    rw [walk]
    simpa only [n,ids,List.append_nil,List.length_nil,Nat.add_zero] using
      extend_count le .nil k j (ih (by simpa [n,ids] using big))
  | @join s t _ _ ia ib =>
    have len : n (.join s t) = n s + n t := by simp [n,ids]
    rw [walk]
    split
    · simp only [Reserve,start,terminal_count,labels,List.length_nil,block] at big ⊢
      omega
    next large =>
      rw [len]
      split
      next left =>
        have a := ia left
        split
        next right =>
          have b := ib right
          have l := close_count le (walk le s)
          have r := close_count le (walk le t)
          simp only [Reserve,fork,cost,labels,List.length_nil] at a b ⊢
          omega
        · exact extend_count le t 0 0 a
      · rw [Nat.add_comm]
        exact extend_count le s 0 0 (ib (by omega))

theorem batch_count (le : Oracle) {s : Tree} (big : block < n s) :
    4096 * cost (batch le s).val ≤ 15*n s := by
  obtain ⟨bin,e,_⟩ := binarize_spec s
  have len : n (binarize s) = n s := congrArg List.length e
  have a := walk_count le bin (by omega)
  have b := close_count le (walk le (binarize s))
  unfold Reserve at a
  unfold batch
  omega

private theorem prune_constructors (s : Tree) (m : Test) :
    mass (prune s m) + n s = mass s + n (prune s m) := by
  unfold prune
  induction s <;> simp only [repair,mass,n,ids,List.length_append] at * <;> omega

theorem batch_nodes (le : Oracle) {s : Tree} (big : block < n s) (m : Test) :
    mass (prune (batch le s).val m) ≤ n (prune (batch le s).val m)+3*cost (batch le s).val := by
  have := prune_constructors (batch le s).val m
  have := (batch_structure le big).1
  omega

theorem sample_nodes_bound (le : Oracle) {s : Tree} (big : block < n s) :
    mass (Eight.pick (batch le s).val).1 ≤ n (Eight.pick (batch le s).val).1 +
      6*cost (batch le s).val :=
  (batch_structure le big).2

/-- The standard eight-wide label bound now gives a strict contraction
of total input mass, including any newly emitted empty operations. -/
theorem children_contract (le : Oracle) {s : Tree} (big : block < n s) (m : Test)
    (volume : 8*(n (Eight.pick (batch le s).val).1 + n (prune (batch le s).val m))
      ≤ 5*n s + 119*cost (batch le s).val) :
    7*(mass (Eight.pick (batch le s).val).1 + mass (prune (batch le s).val m)) ≤ 5*n s := by
  have := batch_count le big
  have := batch_nodes le big m
  have := sample_nodes_bound le big
  omega

end LinearMatroid.Two.Direct
