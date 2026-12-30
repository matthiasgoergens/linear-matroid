import LinearMatroid.BatchMemory
import LinearMatroid.LocalOrder

/-! In an exact trial one may replay a contracted set of winners
by including it in the sample. -/
namespace LinearMatroid.BatchReplay
open Classical LocalOrder
variable {α : Type}

theorem force (M : Rank α) (C A D : Mask α) (xs : List α) (full : ∀ x, x ∈ xs)
    (win : ∀ x t, (∃ a, xs = a ++ x::t) → D x → pick M C A x t) :
    ∀ x t, (∃ a, xs = a ++ x::t) →
      (D x ∨ pick M (fun y => C y ∨ D y) (fun y => A y ∧ ¬ D y) x t ↔
        pick M C A x t) := by
  let F := fun y => C y ∨ D y
  let R := fun y => A y ∧ ¬ D y
  have sub : Sub D A := by
    intro x h
    obtain ⟨a,t,e⟩ := List.append_of_mem (full x)
    exact (win x t ⟨a,e⟩ h).1
  apply exact_at
  · intro x t e h
    rcases h with h|h
    · exact win x t e h
    refine ⟨h.1.1, Rank.smaller ?_ h.2⟩
    simp only [Sub,pool,seen]
    grind
  have a := total M C A xs
  have d := total M C D xs
  have r := total M F R xs
  have e : pool F R xs = pool C A xs := by
    funext x
    simp only [pool,F,R,seen,full, true_and]
    have := sub x
    grind
  rw [e] at r
  rw [show pool C D xs = F by funext x; simp [pool, F, seen, full]] at d
  have le (ys : List α) : tally (pick M C D) ys + tally (pick M F R) ys ≤
      tally (fun x t => D x ∨ pick M F R x t) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have a : pick M C D x t → D x := And.left
      have b : pick M F R x t → ¬ D x := fun h => h.1.2
      simp only [tally]
      grind
  have := le xs
  change tally (pick M C A) xs ≤ tally (fun x t => D x ∨ pick M F R x t) xs
  omega

end LinearMatroid.BatchReplay
