import LinearMatroid.Cover

namespace LinearMatroid
open Classical
noncomputable section
variable {α : Type}

/-- P and D are supersets of a basis and its complement respectively.
Only their intersection is undecided. -/
theorem residual_identity (P D : Mask α) (xs : List α)
    (h : ∀ x ∈ xs, P x ∨ D x) :
    sizeOfMask (fun x => P x ∧ D x) xs + xs.length =
      sizeOfMask P xs + sizeOfMask D xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [sizeOfMask, tally, List.length_cons] at hi ⊢
    by_cases hp : P x <;> by_cases hd : D x <;> simp [hp, hd] at hx ⊢ <;> omega

/-- Both greedy scans are supplied as witnesses. The second scan may use a
different order. The complement hypothesis is where matroid duality enters. -/
theorem two_covers (M N : Rank α) (p d : List (Test α)) (xs ys : List α)
    (perm : xs.Perm ys)
    (complement : ∀ x ∈ xs,
      (∃ pre t, xs = pre ++ x :: t ∧ takeItem M allItems x t) ∨
      (∃ pre t, ys = pre ++ x :: t ∧ takeItem N allItems x t))
    (hp : ∀ q ∈ p, Sound M q xs) (hd : ∀ q ∈ d, Sound N q ys)
    (k : Nat) (cp : ∀ x ∈ xs, k ≤ multiplicity p x)
    (cd : ∀ x ∈ ys, k ≤ multiplicity d x) :
    k * (sizeOfMask (fun x => survives p x ∧ survives d x) xs + xs.length)
      ≤ charge M p xs + charge N d ys := by
  have h : ∀ x ∈ xs, survives p x ∨ survives d x := by
    intro x hx
    rcases complement x hx with ⟨pre,t,eq,hg⟩ | ⟨pre,t,eq,hg⟩
    · exact Or.inl (cover_safe hp ⟨pre,eq⟩ hg)
    · exact Or.inr (cover_safe hd ⟨pre,eq⟩ hg)
  have same : sizeOfMask (survives d) xs = sizeOfMask (survives d) ys := by
    clear h hp hd cp cd complement
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp only [sizeOfMask, tally] at *; omega
    | swap => simp only [sizeOfMask, tally]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [residual_identity _ _ _ h, same, Nat.mul_add]
  exact Nat.add_le_add (cover_bound M p xs k cp) (cover_bound N d ys k cd)

/-- With a one-third reduction per round the total size processed is at
most three times the initial size, even if the last round solves directly. -/
inductive Rounds : Nat → Nat → Prop where
  | last (n) : Rounds n n
  | step {n m total} : 3*m ≤ 2*n → Rounds m total → Rounds n (n+total)

theorem total_size {n total} (h : Rounds n total) : total ≤ 3*n := by
  induction h <;> omega

/-- At a fixed prefix, reports are precisely the actual soft pops plus
currently resident admitted corruptions. The hard and soft pops may differ. -/
theorem resident_excess (hard popped resident report : Mask α) (xs : List α)
    (incl : Sub hard report)
    (union : ∀ x, report x ↔ popped x ∨ resident x)
    (disjoint : ∀ x, popped x → ¬resident x)
    (same : sizeOfMask hard xs = sizeOfMask popped xs) :
    sizeOfMask (fun x => report x ∧ ¬hard x) xs = sizeOfMask resident xs := by
  suffices eq : sizeOfMask (fun x => report x ∧ ¬hard x) xs + sizeOfMask hard xs =
      sizeOfMask resident xs + sizeOfMask popped xs by omega
  clear same
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have hi := incl x
    have hu := union x
    have hd := disjoint x
    simp only [sizeOfMask, tally] at ih ⊢
    by_cases a : hard x <;> by_cases b : popped x <;> by_cases c : resident x <;>
      simp [hu, a, b, c] at hi hd ⊢ <;> omega

/-- Accounting only. Which items may be reported is a separate invariant. -/
theorem credit_step {r d k : Nat} (before : d ≤ r) (after : d + 1 ≤ r + k) :
    (r + k - (d + 1)) + 1 = (r - d) + k := by omega

end
end LinearMatroid
