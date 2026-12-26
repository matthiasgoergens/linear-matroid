import LinearMatroid.Freeze

/-! Free winners after changing the contracted set. -/
namespace LinearMatroid.Rebase
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def free (M : Rank α) (I : Mask α) := pick M I (fun x => ¬ I x)

theorem mono (M : Rank α) {I J : Mask α} (sub : Sub I J)
    {x : α} {t : List α} (h : free M J x t) : free M I x t := by
  refine ⟨fun a => h.1 (sub x a),Rank.smaller ?_ h.2⟩
  intro y hy
  by_cases j : J y
  · exact .inl j
  exact .inr ⟨(hy.resolve_left (fun i => j (sub y i))).1,j⟩

theorem countFree (M : Rank α) (I : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    M.r I + tally (free M I) xs = M.r allItems := by
  have h := total M I (fun x => ¬ I x) xs
  rw [show pool I (fun x => ¬ I x) xs = allItems by
    funext x; simp [pool,seen,full,allItems]; exact Classical.em _] at h
  exact h

/-- The loss outside a guessed pool plus hits inside it equals its rank cost. -/
theorem loss (M : Rank α) (I W : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    M.r I + tally (fun x t => free M I x t ∧ W x) xs +
      tally (fun x t => free M I x t ∧ ¬ W x ∧ ¬ free M (join I W) x t) xs =
      M.r (join I W) := by
  have aux (ys : List α) :
      tally (fun x t => free M I x t ∧ W x) ys +
      tally (fun x t => free M I x t ∧ ¬ W x ∧ ¬ free M (join I W) x t) ys +
      tally (free M (join I W)) ys = tally (free M I) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have imp (h : free M (join I W) x t) : free M I x t ∧ ¬ W x :=
        ⟨mono M (fun _ i => .inl i) h,fun w => h.1 (.inr w)⟩
      simp only [tally]
      grind
  have := countFree M I xs full
  have := countFree M (join I W) xs full
  specialize aux xs
  omega

/-- Any subset W of the old free winners may stay frozen when I₀ shrinks to I. -/
theorem compose (M : Rank α) (I I₀ W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (sub : Sub I I₀)
    (old : ∀ x t, (∃ a, xs = a ++ x::t) → W x → free M I₀ x t) :
    ∀ x t, (∃ a, xs = a ++ x::t) →
      (W x ∨ free M (join I W) x t ↔ free M I x t) := by
  apply exact_at
  · intro x t pos h
    exact h.elim (fun w => mono M sub (old x t pos w)) (mono M (fun _ i => .inl i))
  have c := total M I W xs
  rw [show pool I W xs = join I W by funext x; simp [pool,seen,full,join]] at c
  have aux (ys : List α) : tally (pick M I W) ys + tally (free M (join I W)) ys ≤
      tally (fun x t => W x ∨ free M (join I W) x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a : pick M I W x t → W x := And.left
      have b : free M (join I W) x t → ¬ W x := fun h w => h.1 (.inr w)
      simp only [tally]
      grind
  specialize aux xs
  have := countFree M I xs full
  have := countFree M (join I W) xs full
  omega

/-- Compare two solves with shared contractions I, charging only the
additional rank on the second side. -/
theorem coupling (M : Rank α) (I A B : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (a : Sub I A) (b : Sub I B) :
    M.r I + tally (fun x t => free M A x t ∧ ¬ free M B x t) xs ≤ M.r B := by
  have aux (ys : List α) :
      tally (fun x t => free M A x t ∧ ¬ free M B x t) ys +
        tally (free M B) ys ≤ tally (free M I) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have l : free M A x t → free M I x t := mono M a
      have r : free M B x t → free M I x t := mono M b
      simp only [tally]
      grind
  specialize aux xs
  have := countFree M I xs full
  have := countFree M B xs full
  omega
end
end LinearMatroid.Rebase
