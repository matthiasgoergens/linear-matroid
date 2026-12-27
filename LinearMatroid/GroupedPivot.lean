import LinearMatroid.PivotCover

/-! The random permutation can visit whole independent groups of copies.
Each vertex must have at most one neighbour in any one group. -/
namespace LinearMatroid.PivotCover
open Classical
noncomputable section
variable {α : Type} (adj : α → α → Prop)

theorem wholeGroup (s : α → Prop) (g : List α) (x y : α)
    (ix : x ∈ g) (ny : y ∉ g) (xy : adj x y)
    (free : ∀ z ∈ g, ¬ adj z x) (only : ∀ z ∈ g, adj z y → z = x) :
    kills adj s x y g ↔ s x ∧ s y := by
  refine ⟨alive adj s x y g,?_⟩
  intro ok
  induction g generalizing s with
  | nil => contradiction
  | cons z g ih =>
    by_cases e : z = x
    · exact Or.inl ⟨e,ok.1,ok.2,xy⟩
    refine Or.inr (ih (step adj s z) ((List.mem_cons.mp ix).resolve_left (Ne.symm e))
      (fun w => ny (List.mem_cons_of_mem _ w))
      (fun v hv => free v (List.mem_cons_of_mem _ hv))
      (fun v hv => only v (List.mem_cons_of_mem _ hv)) ?_)
    exact ⟨⟨ok.1,Ne.symm e,fun w => free z (by simp) w.2⟩,
      ⟨ok.2,fun f => ny (by simp [f]),fun w => e (only z (by simp) w.2)⟩⟩

theorem groupSwap (s : α → Prop) (a b : List α) (x y : α)
    (ix : x ∈ a) (iy : y ∈ b) (nx : x ∉ b) (ny : y ∉ a) (xy : adj x y) (yx : adj y x)
    (fa : ∀ z ∈ a, ¬ adj z x) (fb : ∀ z ∈ b, ¬ adj z y)
    (oa : ∀ z ∈ a, adj z y → z = x) (ob : ∀ z ∈ b, adj z x → z = y) :
    kills adj s x y a ↔ kills adj s y x b := by
  rw [wholeGroup adj s a x y ix ny xy fa oa, wholeGroup adj s b y x iy nx yx fb ob]
  exact and_comm

end
end LinearMatroid.PivotCover
