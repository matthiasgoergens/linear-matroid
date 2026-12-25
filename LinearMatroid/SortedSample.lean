import LinearMatroid.TerminalCost

namespace LinearMatroid.Runnable.TerminalPartition

theorem collisions_perm (w : Nat → Nat) {a b E L : List Nat}
    (p : a.Perm b) (q : E.Perm L) : collisions w a E = collisions w b L := by
  have ranks : anchorRank w a = anchorRank w b := by
    funext x
    exact (p.filter (fun y => decide (w y ≤ w x))).length_eq
  have buckets : bucket w a E = bucket w b L := by
    funext x
    unfold bucket
    rw [ranks]
    exact (q.filter _).length_eq
  have sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
    induction h with
    | nil => rfl
    | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega
  unfold collisions
  rw [buckets]
  exact sum (q.map _)

theorem sorted_sample {w : Nat → Nat} {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (inj : ∀ a b, w a = w b → a = b)
    {s : List Nat} (nd : s.Nodup) :
    let a := (sortM s.length s).val lt
    a.Perm s ∧ a.Pairwise (fun x y => w x < w y) := by
  obtain ⟨weak,perm,_⟩ := sort_spec w lt ord s.length s.length s
    (Nat.le_refl _) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨perm, (weak.and (perm.symm.nodup nd)).imp ?_⟩
  intro x y h
  exact Nat.lt_of_le_of_ne h.1 (fun eq => h.2 (inj x y eq))

theorem height_bound {n k : Nat} (h : n < 2^k) : heightOf n ≤ k := by
  unfold heightOf
  cases found : (List.range (n+2)).find? (fun d => decide (n + 1 ≤ 2^d)) with
  | none => exact Nat.zero_le _
  | some d =>
    change d ≤ k
    have hd := List.mem_range.mp (List.mem_of_find?_eq_some found)
    by_cases ok : d ≤ k
    · exact ok
    have hk : k ∈ List.range (n+2) := List.mem_range.mpr (by omega)
    obtain ⟨_,a,b,eq,miss⟩ := List.find?_eq_some_iff_append.mp found
    have sorted := List.pairwise_lt_range (n := n+2)
    rw [eq, List.pairwise_append, List.pairwise_cons] at sorted
    rw [eq,List.mem_append,List.mem_cons] at hk
    rcases hk with l | e | r
    · have := miss k l
      simp at this
      omega
    · omega
    · exact Nat.le_of_lt (sorted.2.1.1 k r)

end LinearMatroid.Runnable.TerminalPartition
