import LinearMatroid.Nomination
import LinearMatroid.Freeze

/-! Every deficient prefix gains in the same parallel nomination round. -/
namespace LinearMatroid.PrefixRepair
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

/-- A batch of distinct nominees W, deleting one nominating row per
nominee, leaves C in place. Hyperplane witnesses alone prove the new rank. -/
theorem spanning (M : Rank α) (C W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (fills : M.r C + sizeOfMask W xs = M.r allItems)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      Nomination.witness M C (fun _ => False) x t) :
    M.r (join C W) = M.r allItems := by
  have cnt (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      sizeOfMask W ys ≤ tally (pick M C W) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [x],by simp [e]⟩
      simp only [sizeOfMask,tally] at ih ⊢
      by_cases h : W x
      · have p := Nomination.projected _ _ _ _ _ (wins x t ⟨a,e⟩ h)
        have q : pick M C W x t := by
          refine ⟨h,Rank.smaller ?_ p.2⟩
          rintro y (b|⟨b,c⟩)
          · exact .inl b
          by_cases d : C y
          · exact .inl d
          exact .inr ⟨b,d,id⟩
        simp [h,q,ih]
      · simp [h]; omega
  have := cnt xs ⟨[],rfl⟩
  have b := Nomination.pool_bound M C W xs full
  have a := total M C W xs
  rw [show pool C W xs = join C W by funext x; simp [pool,seen,join,full]] at a
  omega

/-- If P has a deficiency, some basis row outside P has an exchange
into P. F b is the hyperplane missing b. Otherwise all outside rows
remain independent over P, exceeding total rank. -/
theorem crossing (M : Rank α) (P B : Mask α) (F : α → Mask α)
    (outside : List α) (nd : outside.Nodup) (mem : ∀ b ∈ outside, B b ∧ ¬ P b)
    (row : ∀ b, B b → M.r (F b) < M.r (add b (F b)))
    (other : ∀ b y, B b → B y → y ≠ b → F b y)
    (gap : M.r allItems < M.r P + outside.length)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    ∃ b x, B b ∧ ¬ P b ∧ P x ∧ ¬ F b x := by
  apply Classical.byContradiction
  intro h
  have eq : M.r P + outside.length = M.r (pool P allItems outside) := by
    clear gap
    induction outside with
    | nil =>
      rw [show pool P allItems [] = P by funext y; simp [pool,seen]]
      simp
    | cons b t ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      have a := mem b (by simp)
      specialize ih tail (fun y hy => mem y (List.mem_cons_of_mem _ hy))
      have inc : M.r (pool P allItems t) < M.r (add b (pool P allItems t)) := by
        refine Rank.smaller ?_ (row b a.1)
        rintro y (p|⟨e,_⟩)
        · apply Classical.byContradiction
          intro bad
          exact h ⟨b,y,a.1,a.2,p,bad⟩
        · exact other b y a.1 (mem y (by simp [e])).1 (fun u => fresh (u ▸ e))
      have := M.step b (pool P allItems t)
      rw [show pool P allItems (b::t) = add b (pool P allItems t) by
        funext y; simp [pool,seen,allItems,add,or_left_comm],List.length_cons]
      omega
  have q := total M (pool P allItems outside) allItems xs
  rw [show pool (pool P allItems outside) allItems xs = allItems by
    funext x; simp [pool,seen,allItems,full]] at q
  omega

def hits (P : Mask α) (rows : List α) := sizeOfMask P rows

/-- f maps each row to its nominee. rows lists one heaviest row per
nominee. Any crossing therefore induces a crossing among those rows. -/
theorem gain (P B : Mask α) (f : α → α) (rows : List α)
    (cheap : ∀ b ∈ rows, P b → P (f b))
    (heavy : ∀ b, B b → ∃ a ∈ rows, f a = f b ∧ (P a → P b))
    (cross : ∃ b, B b ∧ ¬ P b ∧ P (f b)) :
    hits P rows < hits P (rows.map f) := by
  obtain ⟨b,hb,late,early⟩ := cross
  obtain ⟨a,mem,eq,le⟩ := heavy b hb
  have e : P (f a) := eq.symm ▸ early
  have l : ¬ P a := fun p => late (le p)
  clear heavy
  have both : hits P rows ≤ hits P (rows.map f) ∧
      (a ∈ rows → hits P rows < hits P (rows.map f)) := by
    clear mem
    induction rows with
    | nil => simp [hits,sizeOfMask,tally]
    | cons x t ih =>
      specialize ih (fun y hy => cheap y (List.mem_cons_of_mem _ hy))
      have u := cheap x (by simp)
      simp only [hits,sizeOfMask,tally,List.map_cons,List.mem_cons] at ih ⊢
      grind
  exact both.2 mem

theorem decay (d : Nat → Nat) (step : ∀ i, d (i+1) ≤ d i - 1) (k : Nat) :
    d k ≤ d 0 - k := by
  induction k with
  | zero => simp
  | succ k ih => have := step k; omega

end
end LinearMatroid.PrefixRepair
