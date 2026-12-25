import Std

/-!
A private separating cut for every edge bounds the size of a forest.
The cuts need not be nested. Cutting at any edge leaves every other
edge on just one side, and both sides contain a vertex.
-/

namespace LinearMatroid.MaskLength

private theorem parts {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : p x <;> simp [he] <;> omega

theorem strict {α : Type} (vs : List α) (es : List (α × α))
    (ends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (nd : es.Nodup)
    (sep : ∀ e ∈ es, ∃ P : α → Bool, P e.1 ≠ P e.2 ∧ ∀ f ∈ es, f ≠ e → P f.1 = P f.2)
    (pos : 0 < vs.length) : es.length < vs.length := by
  induction h : es.length using Nat.strongRecOn generalizing vs es with
  | ind n ih =>
    cases es with
    | nil => simpa [← h]
    | cons e es =>
      obtain ⟨P, diff, rest⟩ := sep e (by simp)
      obtain ⟨u, v⟩ := ends e (by simp)
      obtain ⟨ne, nd'⟩ := List.nodup_cons.mp nd
      have side (p : α → Bool) (hd : p e.1 ≠ p e.2)
          (same : ∀ f ∈ es, p f.1 = p f.2) :
          (es.filter fun f => p f.1).length < (vs.filter p).length := by
        apply ih _ (Nat.lt_of_le_of_lt (List.length_filter_le _ es)
          (by simp [← h])) _ _ _ (List.filter_sublist.nodup nd') _ _ rfl
        · intro f hf
          obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
          obtain ⟨a, b⟩ := ends f (List.mem_cons_of_mem _ hf)
          exact ⟨List.mem_filter.mpr ⟨a, hp⟩,
            List.mem_filter.mpr ⟨b, (same f hf).symm.trans hp⟩⟩
        · intro f hf
          obtain ⟨Q, hQ, hR⟩ := sep f (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1)
          exact ⟨Q, hQ, fun g hg => hR g (List.mem_cons_of_mem _ (List.mem_filter.mp hg).1)⟩
        · cases hp : p e.1 with
          | true => exact List.length_pos_of_mem (List.mem_filter.mpr ⟨u, hp⟩)
          | false =>
            have hq : p e.2 = true := by cases he : p e.2 <;> simp_all
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨v, hq⟩)
      have same : ∀ f ∈ es, P f.1 = P f.2 := by
        intro f hf
        exact rest f (List.mem_cons_of_mem _ hf) (by rintro rfl; exact ne hf)
      have a := side P diff same
      have b := side (fun x => !P x) (by simpa) (fun f hf => by simp [same f hf])
      have c := parts es (fun f => P f.1)
      have d := parts vs P
      simp only [List.length_cons] at h
      omega

theorem bound {α : Type} [DecidableEq α] (vs : List α) (es : List (α × α))
    (ends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (nd : es.Nodup)
    (sep : ∀ e ∈ es, ∃ P : α → Bool, P e.1 ≠ P e.2 ∧ ∀ f ∈ es, f ≠ e → P f.1 = P f.2) :
    es.length ≤ vs.length := by
  cases es with
  | nil => simp
  | cons e es =>
    exact Nat.le_of_lt (strict vs _ ends nd sep (List.length_pos_of_mem (ends e (by simp)).1))

end LinearMatroid.MaskLength
