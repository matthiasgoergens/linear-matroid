import LinearMatroid.TwoSampleDefs

/-! In each sorted batch use positions 1,5,9,... as representatives.
The scale inequality uses each representative together with its next
three neighbours. Rejection certificates use the *previous* three. -/
namespace LinearMatroid.Two.Sample
open Offline

structure Pack where
  reps : IDs
  pick : Test → IDs

structure Local (xs : IDs) (b : Pack) (first : Nat) : Prop where
  sub : b.reps.Sublist xs
  low : xs.length ≤ 4*b.reps.length + first
  high : 4*b.reps.length + first ≤ xs.length + 3
  part : ∀ a, (b.pick a).Sublist xs
  count : ∀ a, 4*b.reps.countP a + first ≤ (b.pick a).length + 3
  scale : ∀ w : Weight, xs.Pairwise (fun x y => w x ≤ w y) →
    ∀ t, xs.countP (cheap w t) ≤ 4*b.reps.countP (cheap w t) + first
  link : ∀ w : Weight, xs.Pairwise (fun x y => w x ≤ w y) →
    ∀ a x, x ∈ b.pick a → ∃ y ∈ b.reps, a y = true ∧ w x ≤ w y

private theorem small_tail (xs : IDs) (short : xs.length ≤ 3) :
    Local xs ⟨[],fun _ => []⟩ 3 := by
  constructor
  · simp
  · simpa
  · simp
  · simp
  · simp
  · intro w _ t
    simpa using Nat.le_trans (List.countP_le_length (p:=cheap w t) (l:=xs)) short
  · simp

private theorem tail (xs : IDs) : ∃ b, Local xs b 3 := by
  induction xs using WellFounded.induction (measure List.length).wf with
  | _ xs ih =>
    by_cases short : xs.length ≤ 3
    · exact ⟨_,small_tail xs short⟩
    let u := xs.take 3
    have len : u.length = 3 := by simp [u]; omega
    have e : u ++ xs.drop 3 = xs := List.take_append_drop _ _
    obtain ⟨y,r,er⟩ : ∃ y r, xs.drop 3 = y::r := by
      cases h : xs.drop 3 with
      | nil =>
        have := List.length_drop (l:=xs) (i:=3)
        rw [h,List.length_nil] at this
        omega
      | cons y r => exact ⟨y,r,rfl⟩
    rw [er] at e
    obtain ⟨b,h⟩ := ih r (by change r.length < xs.length; rw [←e]; simp; omega)
    rw [←e]
    let pick : Test → IDs := fun a => if a y then u ++ y :: b.pick a else b.pick a
    refine ⟨⟨y :: b.reps,pick⟩,?_⟩
    constructor
    · exact (h.sub.cons_cons y).trans (List.sublist_append_right _ _)
    · have := h.low
      simp only [List.length_append,List.length_cons,len]
      omega
    · have := h.high
      simp only [List.length_append,List.length_cons,len]
      omega
    · intro a
      simp only [pick]
      split
      · exact (h.part a).cons_cons y |>.append_left u
      · exact ((h.part a).cons y).trans (List.sublist_append_right _ _)
    · intro a
      have := h.count a
      cases ay : a y <;> simp [pick,ay,len] <;> omega
    · intro w sorted t
      rw [List.pairwise_append,List.pairwise_cons] at sorted
      have ht := h.scale w sorted.2.1.2 t
      have hu := List.countP_le_length (p:=cheap w t) (l:=u)
      have l := sorted.2.1.1
      simp only [List.countP_append,List.countP_cons]
      split
      · omega
      · have hy : ¬cheap w t y = true := by assumption
        have zero : r.countP (cheap w t) = 0 := by
          apply List.countP_eq_zero.mpr; intro x hx
          have := l x hx
          simp [cheap] at hy ⊢; omega
        omega
    · intro w sorted a x hx
      rw [List.pairwise_append,List.pairwise_cons] at sorted
      have more : x ∈ b.pick a → ∃ z ∈ y::b.reps, a z = true ∧ w x ≤ w z := by
        intro m
        obtain ⟨z,hz,zx⟩ := h.link w sorted.2.1.2 a x m
        exact ⟨z,.tail _ hz,zx⟩
      simp only [pick] at hx
      split at hx
      · rcases List.mem_append.mp hx with hx|hx
        · exact ⟨y,.head _,by assumption,sorted.2.2 x hx y (.head _)⟩
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨_,.head _,by assumption,Nat.le_refl _⟩
        exact more hx
      · exact more hx

theorem block (xs : IDs) : ∃ b, Local xs b 0 := by
  cases xs with
  | nil => exact ⟨⟨[],fun _ => []⟩,by constructor <;> simp⟩
  | cons x xs =>
    obtain ⟨b,h⟩ := tail xs
    let pick : Test → IDs := fun a => if a x then x :: b.pick a else b.pick a
    refine ⟨⟨x :: b.reps,pick⟩,?_⟩
    constructor
    · exact h.sub.cons_cons x
    · have := h.low; simp only [List.length_cons]; omega
    · have := h.high; simp only [List.length_cons]; omega
    · intro a
      simp only [pick]
      split
      · exact (h.part a).cons_cons x
      · exact (h.part a).cons x
    · intro a
      have := h.count a
      cases ay : a x <;> simp [pick,ay] <;> omega
    · intro w sorted t
      rw [List.pairwise_cons] at sorted
      have ht := h.scale w sorted.2 t
      simp only [List.countP_cons]
      split
      · omega
      · have hy : ¬cheap w t x = true := by assumption
        have zero : xs.countP (cheap w t) = 0 := by
          apply List.countP_eq_zero.mpr; intro y hy'
          have := sorted.1 y hy'
          simp [cheap] at hy ⊢; omega
        omega
    · intro w sorted a y hy
      rw [List.pairwise_cons] at sorted
      have more : y ∈ b.pick a → ∃ z ∈ x::b.reps, a z = true ∧ w y ≤ w z := by
        intro m
        obtain ⟨z,hz,zx⟩ := h.link w sorted.2 a y m
        exact ⟨z,.tail _ hz,zx⟩
      simp only [pick] at hy
      split at hy
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨_,.head _,by assumption,Nat.le_refl _⟩
        exact more hy
      · exact more hy

end LinearMatroid.Two.Sample
