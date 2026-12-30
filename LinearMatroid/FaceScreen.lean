import LinearMatroid.ImprovingCuts

/-! A certificate that can be found without knowing the face winner.
The expensive-first list has cheaper elements in each tail. -/
namespace LinearMatroid.FaceScreen
open Classical LocalOrder Freeze ImprovingCuts
noncomputable section
variable {α : Type}

/-- C covers improving fundamental exchanges for F. F is allowed to
be hidden. Flipping on C gives at most |C| errors, also on any subset. -/
theorem screen (M : Rank α) (G F C S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (fresh : ∀ x t, (∃ l, xs = l ++ x::t) → x ∉ t)
    (support : α → Mask α)
    (ins : ∀ y b, support y b → F b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (ind : ∀ x, F x → let U := fun y => F y ∧ y ≠ x
                      M.r U < M.r (add x U))
    (cover : ∀ x t, (∃ l, xs = l ++ x::t) →
      ∀ y ∈ t, ¬C y → ∀ b, support y b → ¬C b → b ∈ t)
    (same : sizeOfMask G xs = sizeOfMask F xs)
    (greedy : ∀ x t, (∃ l, xs = l ++ x::t) → (G x ↔ takeItem M allItems x t))
    (rank : tally (takeItem M (fun y => ¬ C y ∨ F y)) xs ≤ sizeOfMask G xs) :
    sizeOfMask (fun x => S x ∧ diff G (diff F C) x) xs ≤ sizeOfMask C xs := by
  have forced (x : α) (t : List α) (pos : ∃ l, xs = l ++ x::t)
      (nc : ¬ C x) (fx : F x) :
      pick M (fun y => C y ∧ F y) (fun y => ¬ C y) x t := by
    have xt := fresh x t pos
    let U := fun y => F y ∧ y ≠ x
    let P := pool (fun y => C y ∧ F y) (fun y => ¬ C y) t
    let ys := xs.filter (fun y => decide (P y))
    have eq : seen allItems ys = P := by
      funext y
      simp [seen,ys,allItems,full y]
    refine ⟨nc,?_⟩
    change M.r P < M.r (add x P)
    rw [← eq]
    apply ImprovingCuts.close M U x ys (ind x fx)
    intro y hy
    have py : P y := (of_decide_eq_true (List.mem_filter.mp hy).2)
    apply Nat.le_of_not_gt
    intro raise
    rcases py with h|h
    · have u : U y := ⟨h.2, fun e => nc (e ▸ h.1)⟩
      rw [show add y U = U by funext z; simp [add]; grind] at raise
      omega
    · apply Nat.not_lt_of_ge (span y)
      refine Rank.smaller ?_ raise
      intro b hb
      exact ⟨ins y b hb,fun e => xt (e ▸ cover x t pos y h.1 h.2 b hb (e.symm ▸ nc))⟩
  have bound := fixed M G F C xs same greedy forced rank
  have count (ys : List α) :
      sizeOfMask (fun x => S x ∧ diff G (diff F C) x) ys +
        2 * sizeOfMask (fun x => C x ∧ diff G F x) ys ≤
      sizeOfMask C ys + sizeOfMask (diff G F) ys := by
    unfold sizeOfMask diff
    induction ys with
    | nil => simp [tally]
    | cons x t ih => simp only [tally]; grind
  have := count xs
  omega

end
end LinearMatroid.FaceScreen
