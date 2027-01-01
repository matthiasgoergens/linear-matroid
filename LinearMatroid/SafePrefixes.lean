import LinearMatroid.CacheUnion

/-! Rejection by a union of k copies gives k disjoint witnesses. -/
namespace LinearMatroid.SafePrefixes
open Revalidate CacheUnion
variable {α ι : Type}

/-- A deletion list shorter than the list of colours misses a whole part. -/
theorem untouched (parts : ι → Keys α)
    (unique : ∀ x i j, parts i x → parts j x → i = j)
    (del : List α) (ids : List ι) (nd : ids.Nodup)
    (small : del.length < ids.length) :
    ∃ i ∈ ids, ∀ x ∈ del, ¬ parts i x := by
  classical
  induction del generalizing ids with
  | nil =>
    cases ids with
    | nil => simp at small
    | cons i is => exact ⟨i,by simp,by simp⟩
  | cons x xs ih =>
    by_cases h : ∃ i ∈ ids, parts i x
    · obtain ⟨i,hi,hit⟩ := h
      obtain ⟨j,hj,clear⟩ := ih (ids.erase i) (nd.erase i) (by
        rw [List.length_erase_of_mem hi]
        simp only [List.length_cons] at small
        omega)
      refine ⟨j,List.mem_of_mem_erase hj,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq|hy
      · subst y
        intro bad
        have := unique x i j hit bad
        subst j
        exact nd.not_mem_erase hj
      · exact clear y hy
    · obtain ⟨j,hj,clear⟩ := ih ids nd (by simp at small; omega)
      refine ⟨j,hj,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq|hy
      · subst y
        exact fun bad => h ⟨j,hj,bad⟩
      · exact clear y hy

/-- J is a coloured basis of the strictly cheaper sampled prefix.
If the test key x fails to augment J, it is already spanned in the
original row after deleting any fewer than k prefix keys. -/
theorem reject (ind : Keys α → Prop) (span : Keys α → Keys α)
    (mono : ∀ {A B}, Sub A B → Sub (span A) (span B))
    (test : ∀ A y, ind A → (¬ span A y ↔ ¬ A y ∧ ind (fun z => A z ∨ z = y)))
    (J : Keys α) (x : α) (fresh : ¬ J x)
    (parts : ι → Keys α) (col : Colours J parts)
    (valid : ∀ i, ind (parts i))
    (fail : ¬ CanAdd (fun _ : ι => ind) J x)
    (ids : List ι) (nd : ids.Nodup)
    (del : List α) (small : del.length < ids.length)
    (live : Keys α) (cover : ∀ y, J y → y ∉ del → live y) :
    span live x := by
  obtain ⟨i,_,clear⟩ := untouched parts col.2 del ids nd small
  have inside : Sub (parts i) live := fun y hy =>
    cover y ((col.1 y).mpr ⟨i,hy⟩) (fun h => clear y h hy)
  apply mono inside
  apply Classical.byContradiction
  intro h
  exact fail ⟨fresh,parts,col,valid,i,((test _ x (valid i)).mp h).2⟩

end LinearMatroid.SafePrefixes
