import LinearMatroid.PivotDepth

namespace LinearMatroid.PivotTags
open PivotDepth

/-- A buffer straddling a fixed gap has at most one straddling
side after a pivot. The components on that side may all straddle. -/
theorem drop (n i left right : Nat) (hi : i < n)
    (lo : left ≤ i) (up : right ≤ n-i-1) (one : left = 0 ∨ right = 0) :
    left + right + loss (n+1) (i+1) ≤ n := by
  unfold loss
  omega

theorem pivot (n : Nat) (left right : Nat → Nat)
    (h : ∀ i, i < n → left i ≤ i ∧ right i ≤ n-i-1 ∧ (left i = 0 ∨ right i = 0)) :
    4 * total n (fun i => left i + right i) ≤ 3 * (n*n) := by
  let f := fun i => left i + right i
  let g := fun i => loss (n+1) (i+1)
  have bound (k : Nat) (hk : k ≤ n) : total k f + total k g ≤ k*n := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [last,last _ g,Nat.succ_mul]
      obtain ⟨a,b,c⟩ := h k hk
      specialize ih (by omega)
      have le : f k + g k ≤ n := drop n k _ _ hk a b c
      omega
  have s := enough (n+1)
  rw [total,show loss (n+1) 0 = 0 by simp [loss],Nat.zero_add,
    Nat.add_sub_cancel,Nat.succ_mul] at s
  have b := bound n (Nat.le_refl n)
  unfold f g at b
  omega

/-- Sum an expected visit budget at any integer cutoff. All quantities
can be scaled to a common denominator for the finite pivot tree. -/
theorem tail (xs : List Nat) (m : Nat) (h : ∀ j, 4 * xs[j]?.getD 0 ≤ 3 *
    (if j = 0 then m else xs[j-1]?.getD 0)) :
    xs.sum ≤ 3*m := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    have a := h 0
    simp at a
    have b := ih x (by
      intro i
      specialize h (i+1)
      cases i <;> simpa using h)
    rw [List.sum_cons]
    omega

end LinearMatroid.PivotTags
