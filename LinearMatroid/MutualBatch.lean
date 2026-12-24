import LinearMatroid.Cover

/-! One-sided batching in a restriction. Greedy runs on the same
decreasing list with the active domain masked. -/
namespace LinearMatroid.MutualBatch
open Classical
noncomputable section
variable {α : Type}

private theorem tight (P Q : α → List α → Prop) (xs : List α)
    (sub : ∀ x t, (∃ l, xs = l ++ x :: t) → P x t → Q x t)
    (le : tally Q xs ≤ tally P xs) :
    ∀ x t, (∃ l, xs = l ++ x :: t) → Q x t → P x t := by
  have count (ys : List α)
      (inc : ∀ x t, (∃ l, ys = l ++ x :: t) → P x t → Q x t) :
      tally P ys ≤ tally Q ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y s ih =>
      have a := inc y s ⟨[], rfl⟩
      have b := ih (fun x t ⟨l,e⟩ => inc x t ⟨y::l, by simp [e]⟩)
      simp only [tally]
      grind
  induction xs with
  | nil => simp
  | cons y s ih =>
    have a := sub y s ⟨[], rfl⟩
    have b : ∀ x t, (∃ l, s = l ++ x :: t) → P x t → Q x t :=
      fun x t ⟨l,e⟩ => sub x t ⟨y::l, by simp [e]⟩
    have h := count s b
    simp only [tally] at le
    rintro x t ⟨_|⟨z,l⟩,e⟩
    · simp at e
      obtain ⟨rfl,rfl⟩ := e
      grind
    · simp at e
      exact ih b (by grind) x t ⟨l,e.2⟩

/-- Deleting winners with distinct replacements. Each new label
already wins after just its own deletion. -/
theorem deleteBatch (M : Rank α) (A D R : Mask α) (xs : List α)
    (outside : ∀ x t, (∃ l, xs = l ++ x :: t) → R x →
      ∃ y, D y ∧ x ≠ y ∧ ¬ D x ∧ takeItem M (fun z => A z ∧ z ≠ y) x t)
    (budget : M.r (seen (fun z => A z ∧ ¬ D z) xs) ≤
      tally (fun x t => (takeItem M A x t ∧ ¬ D x) ∨ R x) xs) :
    ∀ x t, (∃ l, xs = l ++ x :: t) →
      (takeItem M (fun z => A z ∧ ¬ D z) x t ↔ (takeItem M A x t ∧ ¬ D x) ∨ R x) := by
  have inc : ∀ x t, (∃ l, xs = l ++ x :: t) →
      (takeItem M A x t ∧ ¬ D x) ∨ R x → takeItem M (fun z => A z ∧ ¬ D z) x t := by
    rintro x t pos (⟨win,d⟩|r)
    · exact restrict_take (fun _ h => h.1) ⟨win.1,d⟩ win
    obtain ⟨y,dy,_,d,w⟩ := outside x t pos r
    exact restrict_take (fun z h => ⟨h.1,fun e => h.2 (e.symm ▸ dy)⟩) ⟨w.1.1,d⟩ w
  intro x t pos
  refine ⟨tight _ _ xs inc ?_ x t pos,inc x t pos⟩
  rw [greedy_rank]
  exact budget

/-- Adding outsiders that individually evict distinct old winners.
The budget is the cardinality check on the proposed simultaneous answer. -/
theorem insertBatch (M : Rank α) (A D R : Mask α) (xs : List α)
    (evict : ∀ x t, (∃ l, xs = l ++ x :: t) → D x →
      ∃ y, R y ∧ ¬ takeItem M (add y A) x t)
    (budget : tally (fun x t => (takeItem M A x t ∧ ¬ D x) ∨ R x) xs ≤
      M.r (seen (fun z => A z ∨ R z) xs)) :
    ∀ x t, (∃ l, xs = l ++ x :: t) →
      (takeItem M (fun z => A z ∨ R z) x t ↔ (takeItem M A x t ∧ ¬ D x) ∨ R x) := by
  have inc : ∀ x t, (∃ l, xs = l ++ x :: t) →
      takeItem M (fun z => A z ∨ R z) x t → (takeItem M A x t ∧ ¬ D x) ∨ R x := by
    intro x t h w
    by_cases r : R x
    · exact Or.inr r
    have a := w.1.resolve_right r
    refine Or.inl ⟨restrict_take (fun _ u => Or.inl u) a w,?_⟩
    intro d
    obtain ⟨y,ry,no⟩ := evict x t h d
    apply no
    refine restrict_take ?_ (Or.inr a) w
    rintro z (e|u)
    · exact Or.inr (e.symm ▸ ry)
    · exact Or.inl u
  intro x t h
  refine ⟨inc x t h,tight _ _ xs inc ?_ x t h⟩
  rw [greedy_rank]
  exact budget

end
end LinearMatroid.MutualBatch
