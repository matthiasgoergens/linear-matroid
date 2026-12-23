import LinearMatroid.TwoCompileHeap

/-! The heap semantics depend only on comparisons between input labels. -/
namespace LinearMatroid.TwoHeap
open Offline Two Decision

private theorem sorted_pairwise (w : Weight) (xs : IDs) :
    (sorted w xs).Pairwise (fun x y => w x ≤ w y) :=
  (List.pairwise_mergeSort (le := fun x y => decide (w x ≤ w y))
    (by intros; simp_all; omega) (by intros; simp; omega) xs).imp (by simp)

private theorem ordered_reference (s : Tree) (w v : Weight) (inj : injective w)
    (h : ∀ x ∈ ids s, ∀ y ∈ ids s, w x ≤ w y ↔ v x ≤ v y) :
    reference w s = reference v s := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    rw [reference, reference, ia (fun x hx y hy =>
      h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)),
      ib (fun x hx y hy =>
      h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy))]
  | batch s xs k j ih =>
    rw [reference, reference, ih (fun x hx y hy =>
      h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy))]
    let zs := (reference v s).live ++ xs
    have sub : zs ⊆ ids (.batch s xs k j) := by
      intro x hx
      rcases List.mem_append.mp hx with hl | hr
      · exact List.mem_append_left _ ((partition v s).subset
          (List.mem_append_left _ (List.mem_append_right _ hl)))
      · exact List.mem_append_right _ hr
    have p : (sorted v zs).Perm zs := List.mergeSort_perm _ _
    have q : (sorted w zs).Perm zs := List.mergeSort_perm _ _
    have eq : sorted w zs = sorted v zs := by
      apply List.Perm.eq_of_pairwise (le := fun x y => w x ≤ w y)
        (fun x y _ _ a b => inj x y (Nat.le_antisymm a b)) (sorted_pairwise w zs)
        _ (q.trans p.symm)
      exact (sorted_pairwise v zs).imp_of_mem fun hx hy =>
        (h _ (sub (p.subset hx)) _ (sub (p.subset hy))).mpr
    unfold step
    rw [eq]

/-- The raw order type, including ties, fixes all three output lists. -/
theorem reference_congr (s : Tree) (w v : Weight)
    (h : ∀ x ∈ ids s, ∀ y ∈ ids s, w x ≤ w y ↔ v x ≤ v y) :
    reference (encode (ids s) w) s = reference (encode (ids s) v) s := by
  apply ordered_reference _ _ _ (strict _ _)
  intro x hx y hy
  rw [ordered w hx hy, ordered v hx hy]
  have := h x hx y hy
  have := h y hy x hx
  omega

end LinearMatroid.TwoHeap
