import LinearMatroid.Decision

/-! Distinct linear orders on the same labels disagree on some
pair that is consecutive in the first order. -/
namespace LinearMatroid.OddRank
open Offline

theorem forward (a b : IDs) (x y : Nat) (nd : (a ++ x::y::b).Nodup) :
    (a ++ x::y::b).idxOf x < (a ++ x::y::b).idxOf y := by
  obtain ⟨_,tail,dis⟩ := List.nodup_append.mp nd
  have hx : x ∉ a := fun h => dis x h x (by simp) rfl
  have hy : y ∉ a := fun h => dis y h y (by simp) rfl
  have ne : x ≠ y := fun e => (List.nodup_cons.mp tail).1 (by simp [e])
  simp [List.idxOf_append,List.idxOf_cons,hx,hy,ne]

private theorem monotone (p q : IDs)
    (h : ∀ (a b : IDs) (x y : Nat), p = a ++ x::y::b → q.idxOf x ≤ q.idxOf y) :
    p.Pairwise (fun x y => q.idxOf x ≤ q.idxOf y) := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun a b u v e => h (x::a) b u v (by simp [e]))
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have xy := h [] ys x y rfl
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact xy
      · exact Nat.le_trans xy ((List.pairwise_cons.mp tail).1 z hz)

theorem descent {p q : IDs} (nd : p.Nodup) (perm : p.Perm q) (ne : p ≠ q) :
    ∃ (a b : IDs) (x y : Nat), p = a ++ x::y::b ∧ q.idxOf y < q.idxOf x := by
  apply Classical.byContradiction
  intro no
  have sorted := monotone p q (fun a b x y e =>
    Nat.le_of_not_gt (fun bad => no ⟨a,b,x,y,e,bad⟩))
  apply ne
  refine List.Perm.eq_of_pairwise ?_ sorted ?_ perm
  · intro x y hx hy le ge
    have eq := Nat.le_antisymm le ge
    have bound := List.idxOf_lt_length_of_mem (perm.subset hx)
    have left := List.getElem_idxOf bound
    simp only [eq] at left
    exact left.symm.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hy))
  · have nq := perm.nodup_iff.mp nd
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [nq.idxOf_getElem i hi,nq.idxOf_getElem j hj]
    exact Nat.le_of_lt lt

end LinearMatroid.OddRank
