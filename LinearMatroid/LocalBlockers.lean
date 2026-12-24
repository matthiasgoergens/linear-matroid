import LinearMatroid.PathClaims
import LinearMatroid.ConeDeletion

/-! Removing claims hit by target-specific chains before the shared
deletion argument. Which claims are removed can depend on the order. -/
namespace LinearMatroid.LocalBlockers
open Classical
noncomputable section
variable {α : Type}

theorem boundaries (p : α → α → Prop) (refl : ∀ x, p x x) (cheap : α → Prop)
    (lists : List (List α)) (sorted : ∀ l ∈ lists, l.Pairwise p) :
    ∃ ys : List α, ys.length ≤ lists.length ∧
      ∀ l ∈ lists, ∀ z ∈ l, cheap z → ∃ y ∈ ys, cheap y ∧ p z y := by
  induction lists with
  | nil => exact ⟨[],by simp⟩
  | cons l ls ih =>
    obtain ⟨ys,len,h⟩ := ih fun a m => sorted a (.tail _ m)
    by_cases e : ∃ z ∈ l, cheap z
    · obtain ⟨y,_,c,top⟩ := PathClaims.last p refl l (sorted l (.head _)) cheap e
      refine ⟨y::ys,by simpa using len,?_⟩
      intro a m z mz cz
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨y,.head _,c,top z mz cz⟩
      obtain ⟨v,mv,g⟩ := h a m z mz cz
      exact ⟨v,.tail _ mv,g⟩
    · refine ⟨ys,by simp only [List.length_cons]; omega,?_⟩
      intro a m z mz cz
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (e ⟨z,mz,cz⟩)
      exact h a m z mz cz

/-- On a residual claim, every actually cheaper forbidden label
is covered by a global endpoint. No deletion for local chains is needed. -/
theorem residual (M : Rank α) (x : α) (tail u : List α) (A F : Mask α)
    (global cheap : α → Prop) (reach : α → α → Prop)
    (live : A x) (remaining : ∀ z ∈ u, cheap z → global z)
    (covers : ∀ y ∈ tail, F y → ∃ z ∈ u, cheap z ∧ reach z y)
    (cut : ∀ z ∈ u, cheap z → global z → ∀ y ∈ tail, reach z y → ¬A y)
    (win : M.r (fun y => ¬F y) < M.r (add x (fun y => ¬F y))) :
    takeItem M A x tail := by
  apply ConeDeletion.promote M A F x tail live _ win
  intro y m f
  obtain ⟨z,a,c,r⟩ := covers y m f
  exact cut z a c (remaining z a c) y m r

end
end LinearMatroid.LocalBlockers
