import LinearMatroid.LocalOrder

/-! An order putting outsiders earlier can only increase their greedy
count. Lists are expensive first, so earlier in greedy means later here. -/
namespace LinearMatroid.CutEnvelope
open Classical LocalOrder
noncomputable section
variable {α : Type}

def cost (M : Rank α) (C A X : Mask α) :=
  tally (fun x t => X x ∧ pick M C A x t)

theorem poolPerm (C A : Mask α) {u v : List α} (p : u.Perm v) :
    pool C A u = pool C A v := by
  funext x
  simp only [pool,seen,p.mem_iff]

theorem swap (M : Rank α) (C A X : Mask α) (l t : List α) (x y : α)
    (ok : X y → X x) :
    cost M C A X (l ++ x::y::t) ≤ cost M C A X (l ++ y::x::t) := by
  induction l with
  | cons a l ih =>
    have p := poolPerm C A ((List.Perm.swap y x t).append_left l)
    simp only [cost,List.cons_append,tally,pick,p] at ih ⊢
    split <;> omega
  | nil =>
    have p := poolPerm C A (List.Perm.swap y x t)
    have h := total M C A (x::y::t)
    have g := total M C A (y::x::t)
    rw [p] at h
    have u : pick M C A x (y::t) → pick M C A x t := by
      intro z
      refine ⟨z.1, Rank.smaller ?_ z.2⟩
      intro a ha
      exact ha.imp id fun b => ⟨List.mem_cons_of_mem _ b.1,b.2⟩
    simp only [List.nil_append,cost,tally] at h g ⊢
    by_cases a : X x <;> by_cases b : X y <;> simp [a,b] <;> grind

inductive Moves (X : Mask α) : List α → List α → Prop where
  | done (u) : Moves X u u
  | step (l t : List α) (x y : α) {v} (ok : X y → X x)
      (rest : Moves X (l ++ y::x::t) v) : Moves X (l ++ x::y::t) v

theorem monotone (M : Rank α) (C A X : Mask α) {u v : List α}
    (h : Moves X u v) : cost M C A X u ≤ cost M C A X v := by
  induction h with
  | done => exact Nat.le_refl _
  | step l t x y ok _ ih => exact Nat.le_trans (swap M C A X l t x y ok) ih

end
end LinearMatroid.CutEnvelope
