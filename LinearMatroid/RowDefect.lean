import LinearMatroid.Cover

/-! Exact worst simultaneous mistakes of set minima, without a proxy matroid.
Orders are expensive first. The tail is the cheaper prefix. -/
namespace LinearMatroid.RowDefect
open Classical
noncomputable section
variable {α : Type}
variable (M : Rank α) (rows : Mask α → Prop)

def bad (x : α) (t : List α) : Prop :=
  (∃ R, rows R ∧ R x ∧ ∀ y ∈ t, ¬ R y) ∧ ¬ takeItem M allItems x t

/-- U is the union of rows reserved for later mistakes. -/
inductive Chain : Mask α → Nat → Prop where
  | nil (U) : Chain U 0
  | step {U R : Mask α} {x : α} {k : Nat} (row : rows R) (hit : R x) (fresh : ¬ U x)
      (dep : let D := fun y => ¬ U y ∧ ¬ R y
             M.r (add x D) ≤ M.r D)
      (prev : Chain (fun y => U y ∨ R y) k) : Chain U (k+1)

theorem extract (xs : List α) (U : Mask α) (ok : ∀ y ∈ xs, ¬ U y) :
    Chain M rows U (tally (bad M rows) xs) := by
  induction xs generalizing U with
  | nil => exact .nil _
  | cons x t ih =>
    have safe (y) (hy : y ∈ t) := ok y (by simp [hy])
    rw [tally]
    split
    next hb =>
      obtain ⟨⟨R,r,h,avoid⟩,lose⟩ := hb
      rw [Nat.add_comm]
      refine .step r h (ok x (by simp)) ?_ (ih _ ?_)
      · apply Nat.le_of_not_gt
        intro gain
        exact lose ⟨trivial,Rank.smaller (fun y hy => ⟨safe y hy.1,avoid y hy.1⟩) gain⟩
      · exact fun y hy => not_or_intro (safe y hy) (avoid y hy)
    next => simpa using ih U safe

theorem pad (a t : List α) :
    tally (bad M rows) t ≤ tally (bad M rows) (a ++ t) := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    rw [List.cons_append,tally]
    omega

/-- Fill the unused positions in the largest possible cheaper prefix. -/
theorem realise (E : List α) (uniq : E.Nodup) (full : ∀ x, x ∈ E)
    {U : Mask α} {k : Nat} (c : Chain M rows U k) :
    ∃ xs : List α, xs.Nodup ∧ (∀ y, y ∈ xs ↔ ¬ U y) ∧ k ≤ tally (bad M rows) xs := by
  induction c with
  | nil U =>
    exact ⟨E.filter (fun y => decide (¬ U y)), uniq.filter _, by simp [full], Nat.zero_le _⟩
  | @step U R x k row hit fresh dep prev ih =>
    obtain ⟨t,nd,mem,lb⟩ := ih
    let a := E.filter (fun y => decide (¬ U y ∧ R y ∧ y ≠ x))
    have ma (y) : y ∈ a ↔ ¬ U y ∧ R y ∧ y ≠ x := by simp [a,full]
    have eq : seen allItems t = (fun y => ¬ U y ∧ ¬ R y) := by
      funext y
      simp [seen,allItems,mem,not_or]
    have b : bad M rows x t := by
      refine ⟨⟨R,row,hit,fun y hy h => (mem y).mp hy (.inr h)⟩,?_⟩
      intro h
      have g := h.2
      rw [eq] at g
      exact Nat.not_lt_of_ge dep g
    refine ⟨a ++ x::t,?_,?_,Nat.le_trans ?_ (pad M rows a (x::t))⟩
    · apply List.nodup_append.mpr
      refine ⟨uniq.filter _, List.nodup_cons.mpr ⟨fun h => (mem x).mp h (.inr hit),nd⟩,?_⟩
      intro y hy z ht e
      subst z
      obtain ⟨_,r,ne⟩ := (ma y).mp hy
      exact (mem y).mp ((List.mem_cons.mp ht).resolve_left ne) (.inr r)
    · intro y
      simp only [List.mem_append,List.mem_cons,ma,mem]
      grind
    · rw [tally,ite_eq_left b]
      omega

end
end LinearMatroid.RowDefect
