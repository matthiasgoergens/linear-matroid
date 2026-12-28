import LinearMatroid.ImprovingPaths

/-! DENSE_RANK_COVER.md. Recover tentative marks from private neighbours
and charge their Hamming error against the actual projected rank. -/
namespace LinearMatroid.DenseRankCover
open Classical Freeze LocalOrder
variable {α : Type}

def hit (G : α → α → Prop) (C T : Mask α) (x : α) :=
  ∃ y, G x y ∧ ¬ C y ∧ T y

/-- On the intended sample record, a miss has no private witness.
False positives outside the unresolved set use a surviving edge. -/
theorem trace (G : α → α → Prop) (C T unresolved tentative : Mask α)
    (rule : ∀ x, tentative x ↔ hit G C T x ∨ unresolved x) (x : α) :
    (C x → ¬ tentative x → ∀ y, G x y → ¬ C y → ¬ T y) ∧
    (¬ C x → tentative x → ¬ unresolved x →
      ∃ y, G x y ∧ ¬ C x ∧ ¬ C y ∧ T y) := by
  unfold hit at rule
  grind

/-- Adding missed marks to the tentative solution restores the
two-neighbour property irrespective of all extra marks. -/
theorem repair (G : α → α → Prop) (C tentative : Mask α)
    (x a b : α) (two : ¬ C x → ∀ y, G x y → ¬ C y → y = a ∨ y = b) :
    let R := join tentative (fun y => C y ∧ ¬ tentative y)
    ¬ R x → ∀ y, G x y → ¬ R y → y = a ∨ y = b := by
  simp only [join]
  grind

noncomputable def size (A : Mask α) (xs : List α) :=
  tally (fun x _ => A x) xs

/-- Bound a difference of ranks by the number of added marks. -/
theorem change (M : Rank α) (C T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    M.r T ≤ M.r C + size (fun x => T x ∧ ¬ C x) xs := by
  let U : Mask α := fun x => T x ∧ ¬ C x
  have h := total M C U xs
  have k := total M T C xs
  rw [show pool C U xs = pool T C xs by
    funext x; simp [pool, seen, U, full]; grind] at h
  have le (ys : List α) : tally (pick M C U) ys ≤ size U ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      simp only [size, tally, pick] at *
      grind
  change M.r T ≤ M.r C + size U xs
  have := le xs
  omega

/-- Score loss times the denominator b, with density a/b.
C is the benchmark, T the new marks. Use both directions for Lipschitz. -/
theorem score (M : Rank α) (B C T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (a b : Nat) (h : a ≤ b) :
    b * M.r T + a * size (fun x => B x ∧ ¬ T x) xs ≤
      b * M.r C + a * size (fun x => B x ∧ ¬ C x) xs +
      b * (size (fun x => T x ∧ ¬ C x) xs + size (fun x => C x ∧ ¬ T x) xs) := by
  have rows (ys : List α) : size (fun x => B x ∧ ¬ T x) ys ≤
      size (fun x => B x ∧ ¬ C x) ys + size (fun x => C x ∧ ¬ T x) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      simp only [size, tally] at *
      grind
  have r := Nat.mul_le_mul_left b (change M C T xs full)
  have q := Nat.mul_le_mul_left a (rows xs)
  have := Nat.mul_le_mul_right (size (fun x => C x ∧ ¬ T x) xs) h
  simp only [Nat.mul_add] at *
  omega

end LinearMatroid.DenseRankCover
