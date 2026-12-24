import LinearMatroid.PairTower

/-! Two-row projections and column signatures. -/
namespace LinearMatroid.RowSplit
open Classical PairTower
noncomputable section
variable {α : Type}

def signature (D : Rank α) (K : Mask α) (i : α) : Mask α := up D (add i K)

theorem different (D : Rank α) (K : Mask α) {i j : α}
    (a : up D K i) (b : up D K j) :
    signature D K i ≠ signature D K j ↔ up D (add i K) j := by
  have zero : ¬ up D (add j K) j := by
    have e : add j (add j K) = add j K := by funext x; simp [add]
    simp [up,e]
  constructor
  · intro ne
    apply Classical.byContradiction
    intro h
    have g : ¬ up D (add j K) i := by
      unfold up at *
      rw [commute]
      have := D.step i K
      have := D.step j K
      omega
    apply ne
    funext x
    have same (u v : α) (no : ¬up D (add u K) v) :
        up D (add u K) x ↔ up D (add v (add u K)) x := by
      constructor
      · intro p
        have z := D.step v (add x (add u K))
        unfold up at *
        rw [commute x v]
        omega
      · exact Rank.smaller (fun _ t => .inr t)
    unfold signature
    rw [propext (same i j h),propext (same j i g),commute i j]
  · intro rise e
    change signature D K i j at rise
    rw [e] at rise
    exact zero rise

theorem second (M : Rank α) (K : Mask α) (w x : α) (ys : List α)
    (lo : up M K w) (cap : M.r (add x (put (add w K) ys)) ≤ M.r K + 2) :
    up M (put (add w K) ys) x ↔
    up M (add w K) x ∧ ∀ y ∈ ys, ¬ up M (add w K) y := by
  have rises (S : Mask α) (zs : List α) : M.r S ≤ M.r (put S zs) := by
    induction zs with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      rw [put]
      exact Nat.le_trans ih (M.step z _).1
  have flat (S : Mask α) (zs : List α) (eq : ∀ z ∈ zs, ¬ up M S z) :
      M.r (put S zs) = M.r S := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      have no : ¬up M (put S zs) z :=
        fun p => eq z (by simp) (Rank.smaller (incl S zs) p)
      have := ih (fun y m => eq y (by simp [m]))
      have := M.step z (put S zs)
      unfold up at no
      rw [put]
      omega
  constructor
  · intro h
    refine ⟨Rank.smaller (incl _ _) h,?_⟩
    intro y m p
    have mem : ∀ l : List α, y ∈ l → M.r (add y (add w K)) ≤ M.r (put (add w K) l) := by
      intro l
      induction l with
      | nil => simp
      | cons z zs ih =>
        intro e
        rcases List.mem_cons.mp e with rfl | a
        · rw [put,←move]
          exact rises _ _
        · rw [put]
          exact Nat.le_trans (ih a) (M.step z _).1
    have := mem ys m
    unfold up at *
    omega
  · rintro ⟨h,f⟩
    have := flat _ _ f
    have z := rises (add x (add w K)) ys
    rw [move] at z
    unfold up at *
    omega

end
end LinearMatroid.RowSplit
