import LinearMatroid.LocalTransfer
import LinearMatroid.SplitRoutes

/-! A triangular witness for a restricted greedy decision and the rank
inequality behind the two-layer routing cut. Lists are expensive first. -/
namespace LinearMatroid.DefectRoutes
open PairTower
variable {α : Type}

def rises (M : Rank α) (P : Mask α) : List α → Prop
  | [] => True
  | x::t => up M (put P t) x ∧ rises M P t

/-- A list of unit gains can be used in any order. -/
theorem removeOne (M : Rank α) (P : Mask α) (l : List α) (h : rises M P l)
    (x : α) (mem : x ∈ l) :
    up M (fun y => put P l y ∧ y ≠ x) x := by
  induction l with
  | nil => simp at mem
  | cons a t ih =>
    rw [rises] at h
    by_cases e : x = a
    · subst a
      exact Rank.smaller (by unfold Sub; rw [put]; unfold add; grind) h.1
    have s := ih h.2 ((List.mem_cons.mp mem).resolve_left e)
    let Q : Mask α := fun y => put P t y ∧ y ≠ x
    have memPut (u : List α) (m : x ∈ u) : put P u x := by
      induction u with
      | nil => simp at m
      | cons b l recH =>
        rw [put]; exact Or.imp_right recH (List.mem_cons.mp m)
    have inc : Sub (add x Q) (put P t) := by
      have := memPut t ((List.mem_cons.mp mem).resolve_left e)
      unfold Sub add Q
      grind
    have step : up M (add x Q) a := Rank.smaller inc h.1
    have sw := SplitRoutes.edgePivot M Q a x step s
    exact Rank.smaller (by unfold Sub; rw [put]; unfold add Q; grind) sw

/-- A retained label only needs a witness covering its own cheaper tail. -/
theorem retain (M : Rank α) (U P : Mask α) (l : List α) (x : α) (t : List α)
    (hx : U x) (mem : x ∈ l) (h : rises M P l)
    (cover : Sub (seen U t) (put P l)) (once : x ∉ t) : takeItem M U x t :=
  ⟨hx, Rank.smaller (fun y a => ⟨cover y a, fun e => once (e ▸ a.1)⟩)
    (removeOne M P l h x mem)⟩

/-- K consists of the inner predictions and the outsiders of the outer
ideal. I consists of the retained predictions between the two cuts. -/
theorem interval (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (K I F : Mask α) (apart : ∀ x, K x → ¬ I x)
    (inside : Sub (Freeze.join K I) F)
    (keep : ∀ x t a, xs = a ++ x::t → I x → takeItem M (Freeze.join K I) x t) :
    tally (fun x t => K x ∧ takeItem M allItems x t) xs + sizeOfMask I xs ≤ M.r F := by
  have aux (l : List α) (tail : ∃ a, xs = a ++ l) :
      tally (fun x t => K x ∧ takeItem M allItems x t) l + sizeOfMask I l ≤
        tally (takeItem M (Freeze.join K I)) l := by
    unfold sizeOfMask
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      obtain ⟨a,ha⟩ := tail
      specialize ih ⟨a ++ [x], by simp [ha]⟩
      have p := keep x t a ha
      have q (e : K x ∧ takeItem M allItems x t) : takeItem M (Freeze.join K I) x t :=
        restrict_take (fun _ _ => trivial) (Or.inl e.1) e.2
      have f := apart x
      simp only [tally]
      grind
  have a := aux xs ⟨[],rfl⟩
  rw [greedy_rank] at a
  exact Nat.le_trans a (LaminarScreen.rankMono M xs full (fun x h => inside x h.2))

end LinearMatroid.DefectRoutes
