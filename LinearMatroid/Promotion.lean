import LinearMatroid.LocalTimes

/-! Joint promotion budget for incomplete comparisons. Lists are expensive first. -/
namespace LinearMatroid.Promotion
open LocalOrder Classical Freeze
variable {α : Type} (M : Rank α) (D : Mask α) (R : α → Mask α)

/-- Earlier targets and all their requested predecessors. -/
def past (t : List α) : Mask α := fun x => x ∈ t ∨ ∃ y ∈ t, R y x

inductive Run : List α → Prop
  | nil : Run []
  | cons {y t} : Run t → D y →
      M.r (join (past R t) (R y)) < M.r (add y (join (past R t) (R y))) → Run (y::t)

/-- A joint bound on runs tolerates a rank charge for all exceptional
endpoints together. No assumption on the overlap of the receipts. -/
theorem transfer (xs : List α) (full : ∀ x, x ∈ xs) (Z : Mask α)
    (cert : ∀ y t, (∃ a, xs = a ++ y::t) → D y → ¬Z y →
      ∀ x, R y x → ¬Z x → x ∈ t)
    (b : Nat) (bound : ∀ l, Run M D R l → l.length ≤ b) :
    tally (fun y t => D y ∧ takeItem M allItems y t) xs ≤ b + M.r Z := by
  let W := fun y t => D y ∧ takeItem M allItems y t
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      ∃ l, Run M D R l ∧ Sub (past R l) (pool Z allItems ys) ∧
        tally W ys + tally (pick M Z allItems) ys ≤
          l.length + tally (takeItem M allItems) ys := by
    induction ys with
    | nil => exact ⟨[],.nil,by simp [Sub,past],by simp [tally]⟩
    | cons y t ih =>
      obtain ⟨a,e⟩ := tail
      obtain ⟨l,run,sub,c⟩ := ih ⟨a ++ [y],by simp [e]⟩
      have bigger : Sub (pool Z allItems t) (pool Z allItems (y::t)) := by
        rintro x (z|⟨m,w⟩)
        · exact .inl z
        exact .inr ⟨List.mem_cons_of_mem _ m,w⟩
      have win : pick M Z allItems y t → takeItem M allItems y t :=
        fun p => ⟨trivial,Rank.smaller (fun _ g => Or.inr g) p.2⟩
      have dw : W y t → takeItem M allItems y t := And.right
      by_cases h : D y ∧ pick M Z allItems y t
      · have nz : ¬Z y := fun z => TreeSpans.flat xs full (M := M)
          (S := pool Z allItems t) (fun _ g => g) (Or.inl z) rfl h.2.2
        have s : Sub (join (past R l) (R y)) (pool Z allItems t) := by
          rintro x (p|r)
          · exact sub x p
          by_cases z : Z x
          · exact .inl z
          exact .inr ⟨cert y t ⟨a,e⟩ h.1 nz x r z,trivial⟩
        refine ⟨y::l,.cons run h.1 (Rank.smaller s h.2.2),?_,?_⟩
        · rintro x (m|⟨j,m,u⟩)
          · rcases List.mem_cons.mp m with rfl|m
            · exact .inr ⟨by simp,trivial⟩
            exact bigger x (sub x (.inl m))
          rcases List.mem_cons.mp m with rfl|m
          · exact bigger x (s x (.inr u))
          exact bigger x (sub x (.inr ⟨j,m,u⟩))
        simp only [tally,List.length_cons]; grind
      refine ⟨l,run,fun x g => bigger x (sub x g),?_⟩
      have no : W y t → ¬pick M Z allItems y t := fun w p => h ⟨w.1,p⟩
      rw [tally,tally,tally]; grind
  obtain ⟨l,u,_,c⟩ := aux xs ⟨[],rfl⟩
  have len := bound l u
  have r := total M Z allItems xs
  rw [show pool Z allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at r
  rw [greedy_rank,show seen allItems xs = allItems by funext x; simp [seen,full]] at c
  change tally W xs ≤ _
  omega
end LinearMatroid.Promotion
