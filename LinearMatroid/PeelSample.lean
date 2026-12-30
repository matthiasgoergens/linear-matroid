import LinearMatroid.SplitSample

/-! Counting sampled dependencies in a synthetic elimination order.
The actual prices and the elimination order may be unrelated. -/
namespace LinearMatroid.PeelSample
open Classical LocalOrder SplitSample
noncomputable section
variable {α : Type}

def nullity (M : Rank α) (C H : Mask α) (xs : List α) :=
  sizeOfMask H xs - tally (pick M C H) xs

theorem accounting (M : Rank α) (C H : Mask α) (xs : List α) :
    nullity M C H xs + tally (pick M C H) xs = sizeOfMask H xs := by
  have h : tally (pick M C H) xs ≤ sizeOfMask H xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have : pick M C H x t → H x := fun h => h.1
      simp only [sizeOfMask,tally] at *
      grind
  unfold nullity
  omega

theorem reorder (M : Rank α) (C H : Mask α) (xs ys : List α) (perm : xs.Perm ys) :
    nullity M C H xs = nullity M C H ys := by
  have e : pool C H xs = pool C H ys := by
    funext y
    simp only [pool,seen,perm.mem_iff]
  have s : sizeOfMask H xs = sizeOfMask H ys := by
    clear e
    induction perm with
    | nil => rfl
    | cons x _ ih => simp only [sizeOfMask,tally] at *; omega
    | swap x y l => simp only [sizeOfMask,tally]; omega
    | trans _ _ a b => exact a.trans b
  have a := total M C H xs
  have b := total M C H ys
  rw [e] at a
  unfold nullity
  omega

/-- Each sampled pivot spanned by its sampled later helpers costs a rank unit. -/
theorem triangular (M : Rank α) (C H : Mask α) (P : α → List α → Prop)
    (helpers : α → List α → Mask α)
    (ok : ∀ x t, P x t → H x ∧ Sub (helpers x t) (pool C H t) ∧
      M.r (add x (helpers x t)) ≤ M.r (helpers x t)) (xs : List α) :
    tally P xs ≤ nullity M C H xs := by
  suffices tally P xs + tally (pick M C H) xs ≤ sizeOfMask H xs by
    have := accounting M C H xs
    omega
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have a : P x t → H x := fun h => (ok x t h).1
    have b : pick M C H x t → H x := fun h => h.1
    have c : P x t → ¬pick M C H x t := fun h g =>
      Nat.not_lt_of_ge (ok x t h).2.2 (Rank.smaller (ok x t h).2.1 g.2)
    simp only [sizeOfMask,tally] at *
    grind

/-- On retained global winners outside X, local nullity lower bounds the test. -/
theorem detect (M : Rank α) (C X U H : Mask α) (xs : List α)
    (wins : ∀ x t, x :: t <:+ xs → H x → pick M C U x t ∧ ¬ X x) :
    nullity M X H xs ≤ tally (right M C X U) xs := by
  suffices sizeOfMask H xs ≤ tally (right M C X U) xs + tally (pick M X H) xs by
    unfold nullity
    omega
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have step := ih (fun y s h => wins y s (h.trans (List.suffix_cons x t)))
    have a : H x → right M C X U x t ∨ pick M X H x t := by
      intro hx
      obtain ⟨w,o⟩ := wins x t (List.suffix_refl _) hx
      by_cases b : pick M X U x t
      · right
        refine ⟨hx,Rank.smaller ?_ b.2⟩
        rintro y (g|⟨m,h⟩)
        · exact Or.inl g
        obtain ⟨l,r,e⟩ := List.append_of_mem m
        have hs : y :: r <:+ x :: t := ⟨x :: l, by simp [← e]⟩
        exact Or.inr ⟨m,(wins y r hs h).1.1⟩
      exact Or.inl ⟨w,o,b⟩
    simp only [sizeOfMask,tally] at *
    grind

end
end LinearMatroid.PeelSample
