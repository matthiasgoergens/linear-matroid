import LinearMatroid.Cover

/-! Rank identities for a rectangular profile pivot. A is the prefix
of outsiders together with the suffix of rows, omitting both pivot labels. -/
namespace LinearMatroid.RankProfile
open Classical
noncomputable section
variable {α : Type}

/-- The increment of an outsider is monotone as rows are released. -/
theorem monotone (M : Rank α) (A D : Mask α) (sub : Sub D A) (x : α)
    (gain : M.r (add x A) = M.r A + 1) :
    M.r (add x D) = M.r D + 1 := by
  have := Rank.smaller sub (x := x) (M := M) (by omega)
  have := M.step x D
  omega

/-- Exactly one unit disappears in rectangles containing both endpoints.
Use addition to avoid any side condition on truncated subtraction. -/
theorem pivot (M : Rank α) (A : Mask α) (x b : α) (col row : Prop)
    (fresh : ¬ col → M.r A < M.r (add x A))
    (parallel : ¬ row → M.r (add b A) = M.r (add x A) ∧
                       M.r (add b (add x A)) = M.r (add x A)) :
    M.r (if row then (if col then add x A else A)
         else add b (if col then add x A else A)) + 1 =
    M.r (add x A) + (if row then 0 else 1) + (if col ∧ row then 1 else 0) := by
  have := M.step x A
  by_cases r : row <;> by_cases c : col <;> simp [r,c] <;> grind

/-- Shared circuit support besides the pivot row suffices for parallelism
even after arbitrary outsiders are included. -/
theorem parallel_over (M : Rank α) (D A : Mask α) (x b : α) (sub : Sub D A)
    (h : M.r (add b (add x D)) = M.r (add x D))
    (k : M.r (add x (add b D)) = M.r (add b D)) :
    M.r (add b A) = M.r (add x A) ∧
    M.r (add b (add x A)) = M.r (add x A) := by
  have e : add b (add x A) = add x (add b A) := by
    funext y; simp [add,or_left_comm]
  have inc (z : α) : Sub (add z D) (add z A) := fun y a => a.imp_right (sub y)
  have := M.diminish b _ _ (inc x)
  have := M.diminish x _ _ (inc b)
  have := M.step b (add x A)
  have := M.step x (add b A)
  have he := congrArg M.r e
  omega

/-- Replacing a row by an outsider changes off-pivot adjacency only
along a two-edge cross. Two reciprocal pairs cannot block one another. -/
theorem persist (E N : Nat → Nat → Prop) (x b u v : Nat)
    (change : ∀ i j, i ≠ x → j ≠ b → ¬ (N i j ↔ E i j) → E i b ∧ E x j)
    (diff : x ≠ u) (other : b ≠ v)
    (xMin : ∀ i, E i b → x ≤ i) (bMax : ∀ j, E x j → j ≤ b)
    (uMin : ∀ i, E i v → u ≤ i) (vMax : ∀ j, E u j → j ≤ v)
    (uv : E u v) :
    N u v ∧ (∀ i, i ≠ x → N i v → u ≤ i) ∧ (∀ j, j ≠ b → N u j → j ≤ v) := by
  grind

end
end LinearMatroid.RankProfile
