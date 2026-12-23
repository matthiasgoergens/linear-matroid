import LinearMatroid.PacketPass
import LinearMatroid.ForestRank

/-! Index-by-index comparisons in the two packet passes of check_laminar.py.
Sorting describes the reference answers only. The comparison algorithm need
not actually order these outputs. -/

namespace LinearMatroid.LaminarPackets
open Offline

/-- The ascending output at a node, with repetitions retained. -/
def ascending (v : Weight) (s : Forest.Tree) : Sync.Bag :=
  (Forest.reference v s).live.mergeSort

private theorem sorted_low {xs : Sync.Bag} (h : xs.Pairwise (· ≤ ·)) (t i : Nat)
    (hi : i < xs.length) : xs[i] < t ↔ i < Sync.low t xs := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      rw [List.pairwise_cons] at h
      simp only [List.getElem_cons_zero, Sync.low_cons]
      by_cases e : x < t
      · simp [e]
      · have z := Sync.low_zero (t := t) (l := xs)
          (fun y hy => Nat.le_trans (Nat.not_lt.mp e) (h.1 y hy))
        simp [e,z]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      rw [List.pairwise_cons] at h
      simp only [List.getElem_cons_succ, Sync.low_cons]
      rw [ih h.2 _]
      by_cases e : x < t
      · simp [e]
      · have z := Sync.low_zero (t := t) (l := xs)
          (fun y hy => Nat.le_trans (Nat.not_lt.mp e) (h.1 y hy))
        simp [e,z]

theorem ascending_iff (v : Weight) (s : Forest.Tree) (t i : Nat)
    (hi : i < (ascending v s).length) :
    (ascending v s)[i] < t ↔ i < Forest.eval (cheap v t) s := by
  have h : (ascending v s).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) _).imp (by simp)
  rw [sorted_low h, ← (Forest.reference_counts v s t).1]
  exact Iff.of_eq (congrArg (fun k => i < k) (Sync.low_perm (List.mergeSort_perm _ _) _))

private theorem bound {v : Weight} {s : Forest.Tree} {i t : Nat}
    (h : i < Forest.eval (cheap v t) s) : i < (ascending v s).length := by
  rw [← (Forest.reference_counts v s t).1] at h
  rw [ascending,List.length_mergeSort]
  exact Nat.lt_of_lt_of_le h (Sync.low_le _ _)

/-- The i-th sampled survivor dominates the 12i-th full survivor
(counted from one). -/
theorem high_indices {v : Weight} {p : PacketTree} (g : valid false v p)
    (i : Nat) (hi : i < (ascending v (samp false p)).length) :
    ∃ h : 12 * (i + 1) - 1 < (ascending v (orig p)).length,
      (ascending v (orig p))[12 * (i + 1) - 1] ≤ (ascending v (samp false p))[i] := by
  let t := (ascending v (samp false p))[i] + 1
  have m := (ascending_iff v (samp false p) t i hi).mp (Nat.lt_succ_self _)
  have e := scale g t
  simp only [Bool.false_eq_true, ite_false] at e
  have a : 12 * (i + 1) - 1 < Forest.eval (cheap v t) (orig p) := by omega
  exact ⟨bound a, Nat.le_of_lt_succ ((ascending_iff _ _ t _ (bound a)).mpr a)⟩

/-- With zero-based indices the full survivor at i dominates the sampled
survivor at floor(i/12). -/
theorem low_indices {v : Weight} {p : PacketTree} (g : valid true v p)
    (i : Nat) (hi : i < (ascending v (orig p)).length) :
    ∃ h : i / 12 < (ascending v (samp true p)).length,
      (ascending v (samp true p))[i / 12] ≤ (ascending v (orig p))[i] := by
  let t := (ascending v (orig p))[i] + 1
  have m := (ascending_iff v (orig p) t i hi).mp (Nat.lt_succ_self _)
  have e := scale g t
  simp only [ite_true] at e
  have a : i / 12 < Forest.eval (cheap v t) (samp true p) := by omega
  exact ⟨bound a, Nat.le_of_lt_succ ((ascending_iff _ _ t _ (bound a)).mpr a)⟩

end LinearMatroid.LaminarPackets
