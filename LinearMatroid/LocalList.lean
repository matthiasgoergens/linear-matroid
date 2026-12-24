import LinearMatroid.Repair

/-! Exact minimum error consistent with a local order. Lists are
expensive first. B is the prediction, A is the inspected subset. -/
namespace LinearMatroid.LocalList
open Classical LocalOrder Freeze Repair
noncomputable section
variable {α : Type}

def penalty (M : Rank α) (B A : Mask α) :=
  tally (fun x t => ¬ B x ∧ pick M (fun z => B z ∧ ¬ A z) A x t)

/-- Restrict away uninspected outsiders, then contract uninspected
insiders. Neither operation increases the number of unexpected winners. -/
theorem bound (M : Rank α) (B A : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    penalty M B A xs ≤ errors M B allItems xs := by
  apply Nat.le_trans _ (inherit_error M B (join B A) allItems
    (fun _ h => Or.inl h) (fun _ _ => trivial) xs full)
  clear full
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp (h : ¬ B x ∧ pick M (fun z => B z ∧ ¬ A z) A x t) :
        ¬ B x ∧ takeItem M (join B A) x t := by
      refine ⟨h.1, Or.inr h.2.1, Rank.smaller ?_ h.2.2⟩
      intro y hy
      by_cases a : A y
      · exact Or.inr ⟨hy.1,a⟩
      · exact Or.inl ⟨hy.2.resolve_right a,a⟩
    unfold penalty errors at *
    simp only [tally]
    grind

def keep (A : Mask α) (xs : List α) := xs.filter (fun x => decide (A x))

theorem only_local (M : Rank α) (B A : Mask α) (xs : List α) :
    penalty M B A xs = penalty M B A (keep A xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : seen A (keep A xs) = seen A xs := by
      funext x; simp [keep,seen]
    by_cases h : A x
    · rw [show keep A (x::xs) = x::keep A xs by simp [keep,h]]
      unfold penalty at *
      have e : pool (fun z => B z ∧ ¬ A z) A (keep A xs) = pool (fun z => B z ∧ ¬ A z) A xs := by
        funext y; simp only [pool,eq]
      simp only [tally,pick,e] at ih ⊢
      rw [ih]
      congr 2
    · rw [show keep A (x::xs) = keep A xs by simp [keep,h]]
      unfold penalty at *
      simp [tally,pick,h] at *
      exact ih

private theorem joinErrors (M : Rank α) (B : Mask α) (l t : List α) :
    errors M B allItems (l ++ t) =
      tally (fun x u => ¬ B x ∧ takeItem M allItems x (u ++ t)) l +
        errors M B allItems t := by
  induction l with
  | nil => simp [errors,tally]
  | cons x l ih =>
    unfold errors at *
    simp only [List.cons_append,tally,ih,Nat.add_assoc]

/-- For a basis B the spanning hypothesis follows from maximal rank.
Put frozen members first, inspect A, then process everything else. -/
theorem attain (M : Rank α) (B A : Mask α) (early mid late : List α)
    (frozen : ∀ x, x ∈ early ↔ B x ∧ ¬ A x)
    (localItems : ∀ x, x ∈ mid ↔ A x)
    (span : ∀ U, Sub B U → ∀ x, M.r (add x U) ≤ M.r U) :
    errors M B allItems (late ++ (mid ++ early)) = penalty M B A mid := by
  rw [joinErrors, joinErrors M B mid]
  have first : errors M B allItems early = 0 := by
    have sub : ∀ x ∈ early, B x := fun x hx => ((frozen x).mp hx).1
    clear frozen
    induction early with
    | nil => rfl
    | cons x t ih =>
      have := ih (fun y hy => sub y (by simp [hy]))
      have h := sub x (by simp)
      unfold errors at *
      simp [tally,h,this]
  have last : tally (fun x u => ¬ B x ∧ takeItem M allItems x (u ++ (mid ++ early))) late = 0 := by
    induction late with
    | nil => rfl
    | cons x t ih =>
      have h : ¬ takeItem M allItems x (t ++ (mid ++ early)) := by
        intro a
        apply Nat.not_le_of_lt a.2
        apply span
        intro y hy
        exact ⟨by simp [localItems,frozen]; grind, trivial⟩
      simp [tally,h,ih]
  rw [first,last,Nat.zero_add,Nat.add_zero]
  have sub : ∀ x ∈ mid, A x := fun x hx => (localItems x).mp hx
  clear localItems last
  induction mid with
  | nil => rfl
  | cons x t ih =>
    have eq : seen allItems (t ++ early) = pool (fun z => B z ∧ ¬ A z) A t := by
      funext y
      have := sub y
      simp [seen,allItems,pool,frozen] at *
      grind
    have h := sub x (by simp)
    specialize ih (fun y hy => sub y (by simp [hy]))
    unfold penalty at *
    simp only [tally,takeItem,pick,eq,h,allItems,true_and] at ih ⊢
    rw [ih]

end
end LinearMatroid.LocalList
