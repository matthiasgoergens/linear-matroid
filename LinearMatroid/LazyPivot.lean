import LinearMatroid.PivotDepth

/-! Fix all labels but x. Gap i is the number of other labels before x.
Threshold b is the zero-based index of the first other label spanning x
together with its predecessors. Pivot rank t is zero-based after insertion. -/
namespace LinearMatroid.LazyPivot
open PivotDepth

def witness (i b : Nat) := if i ≤ b then b+1 else b

def separated (i b t : Nat) :=
  (i ≤ t ∧ t ≤ witness i b) ∨ (witness i b ≤ t ∧ t ≤ i)

theorem left {b t i : Nat} (h : t ≤ b) (a : i ≤ t) : separated i b t := by
  unfold separated witness
  split <;> omega

theorem right {b t i : Nat} (h : b < t) (a : t ≤ i) : separated i b t := by
  unfold separated witness
  split <;> omega

/-- For fixed pivot rank, inject the triangle's worth of credits into
distinct insertion positions that settle x. -/
def slot (n b t j : Nat) := if t ≤ b then j else n-1-j

theorem slots {n b t j : Nat} (ht : t < n) (hj : j < loss n t) :
    slot n b t j < n ∧ separated (slot n b t j) b t := by
  unfold slot
  unfold loss at hj
  split
  · exact ⟨by omega,left (by omega) (by omega)⟩
  · exact ⟨by omega,right (by omega) (by omega)⟩

theorem distinct {n b t i j : Nat} (hi : i < loss n t) (hj : j < loss n t)
    (eq : slot n b t i = slot n b t j) : i = j := by
  unfold loss at *
  unfold slot at eq
  split at eq <;> omega

theorem per_label (n b t : Nat) (ht : t < n) (survive : List Nat)
    (nd : survive.Nodup) (valid : ∀ i ∈ survive, i < n ∧ ¬ separated i b t) :
    survive.length + loss n t ≤ n := by
  let out := (List.range (loss n t)).map (slot n b t)
  have dis : (survive ++ out).Nodup := by
    refine List.nodup_append.mpr ⟨nd,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
        (fun hi hj ne e => ne (distinct (List.mem_range.mp hi) (List.mem_range.mp hj) e))
        List.nodup_range)
    · intro x hx y hy e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact (valid x hx).2 (e.symm ▸ (slots (b:=b) ht (List.mem_range.mp hj)).2)
  have sub : survive ++ out ⊆ List.range n := by
    intro i hi
    apply List.mem_range.mpr
    rcases List.mem_append.mp hi with a|a
    · exact (valid i a).1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
    exact (slots (b:=b) ht (List.mem_range.mp hj)).1
  simpa [out] using dis.length_le_of_subset sub

theorem budget (n b : Nat) (survive : Nat → List Nat)
    (nd : ∀ t, (survive t).Nodup)
    (valid : ∀ t < n, ∀ i ∈ survive t, i < n ∧ ¬ separated i b t) :
    n*(n-1) + 4 * total n (fun t => (survive t).length) ≤ 4 * (n*n) :=
  pivot_budget n n _ fun t ht => per_label n b t ht _ (nd t) (valid t ht)

end LinearMatroid.LazyPivot
