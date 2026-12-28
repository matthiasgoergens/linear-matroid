import LinearMatroid.ImprovingCuts
import LinearMatroid.Nomination

/-! Certify only a subset of the rows of a reference basis. -/
namespace LinearMatroid.RowBlocks
open Classical LocalOrder Nomination
noncomputable section
variable {α : Type}

/-- A winning local test supplies the witness needed to restore suspended
columns. Other rows can be provisionally contracted regardless of price. -/
theorem localWitness (M : Rank α) (B C J A : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (xs : List α) (full : ∀ y, y ∈ xs)
    (contract : Sub C (fun b => B b ∧ ¬ A b)) (ok : Sub A (allowed C J))
    (x : α) (t : List α)
    (cross : ∀ y ∈ t, allowed C J y → ¬ A y → ∀ b, support y b → A b → b ∈ t)
    (win : pick M (fun b => B b ∧ ¬ A b) A x t) :
    witness M C J x t := by
  let U := pool (fun b => B b ∧ ¬ A b) A t
  let F := pool C (allowed C J) t
  let l := xs.filter (fun y => decide (F y))
  have mem (y : α) : y ∈ l ↔ F y := by simp [l,full]
  have e : seen allItems l = F := by funext y; simp [seen,allItems,mem]
  refine ⟨ok x win.1,F,fun _ h => .inl h,fun _ h => .inr h,?_⟩
  rw [← e]
  apply ImprovingCuts.close M U x l win.2
  intro y hy
  by_cases u : U y
  · rw [show add y U = U by funext z; simp [add]; grind]
    exact Nat.le_refl _
  have f := (mem y).mp hy
  have h := f.resolve_left (fun c => u (.inl (contract y c)))
  have a : ¬ A y := fun p => u (.inr ⟨h.1,p⟩)
  apply Nat.le_of_not_gt
  intro inc
  apply Nat.not_lt_of_ge (span y)
  refine Rank.smaller ?_ inc
  intro b hb
  by_cases v : A b
  · exact .inr ⟨cross y h.1 h.2 a b hb v,v⟩
  exact .inl ⟨ins y b hb,v⟩

theorem recover (M : Rank α) (B C J W : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (xs : List α) (full : ∀ y, y ∈ xs)
    (disj : Sub (core W J) (outside C))
    (fills : M.r C + sizeOfMask W xs = M.r allItems)
    (blocks : ∀ x t, (∃ a, xs = a ++ x::t) → W x → ∃ A : Mask α,
      Sub C (fun b => B b ∧ ¬ A b) ∧ Sub A (allowed C J) ∧
      (∀ y ∈ t, allowed C J y → ¬ A y → ∀ b, support y b → A b → b ∈ t) ∧
      pick M (fun b => B b ∧ ¬ A b) A x t)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    (pick M C (outside C) x t ↔ pick M C (core W J) x t) ∧
    (pick M C (core W J) x t → takeItem M allItems x t) := by
  refine restore M C J W xs full disj fills ?_ x t pos
  intro y u p w
  obtain ⟨A,c,o,h,v⟩ := blocks y u p w
  exact localWitness M B C J A support ins span xs full c o y u h v

/-- Clear denominators in expected child sizes. -/
theorem progress (n s h sample live rest : Nat)
    (half : 2*sample ≤ s+h) (filter : live ≤ 2*h)
    (lift : rest+s+h ≤ n+live) :
    2*(sample+rest)+s ≤ 2*n+3*h := by omega

theorem score (mass kept dropped columns errors : Nat)
    (rows : mass ≤ kept + dropped) (budget : dropped + columns ≤ errors) :
    mass + 35*columns ≤ kept + 35*errors := by omega

end
end LinearMatroid.RowBlocks
