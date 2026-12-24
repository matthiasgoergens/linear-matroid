import LinearMatroid.Freeze

/-! A basis defect pays simultaneously for every release from that basis. -/
namespace LinearMatroid.FaceBudget
open Classical Freeze LocalOrder
noncomputable section
variable {α : Type}

theorem mono (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {C B : Mask α} (sub : Sub C B) : M.r C ≤ M.r B := by
  have h := total M C B xs
  rw [show pool C B xs = B by
    funext x; simp [pool,seen,full]; exact sub x] at h
  omega

/-- The rank defect below an independent mask or above a spanning
mask cannot exceed the defect of the mask itself. -/
theorem sandwich (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C B U : Mask α) (cb : Sub C B) (bu : Sub B U)
    (ind : M.r B = sizeOfMask B xs) (spans : M.r allItems = M.r B) :
    M.r C + N.r B ≤ N.r C + M.r B ∧ M.r U + N.r B ≤ N.r U + M.r B := by
  have count (K : Rank α) (P A : Mask α) (ys : List α) :
      tally (pick K P A) ys ≤ sizeOfMask A ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y t ih =>
      have sub : pick K P A y t → A y := fun h => h.1
      simp only [sizeOfMask,tally] at *
      grind
  let X := fun x => B x ∧ ¬ C x
  have split : sizeOfMask C xs + sizeOfMask X xs = sizeOfMask B xs := by
    clear ind full
    induction xs with
    | nil => rfl
    | cons x t ih =>
      simp only [sizeOfMask,tally,X] at *
      have := cb x
      grind
  have small := count M (fun _ => False) C xs
  have a := total M (fun _ => False) C xs
  rw [M.zero, show pool (fun _ => False) C xs = C by funext x; simp [pool,seen,full]] at a
  have b := total N C X xs
  rw [show pool C X xs = B by
    funext x; simp [pool,seen,full,X]; have := cb x; grind] at b
  have := count N C X xs
  have := mono N xs full bu
  have := mono M xs full (show Sub U allItems from fun _ _ => trivial)
  omega

theorem allReleases (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C B U : Mask α) (cb : Sub C B) (bu : Sub B U)
    (ind : M.r B = sizeOfMask B xs) (spans : M.r allItems = M.r B)
    (left right : Nat) (lo : left + N.r C ≤ M.r C) (hi : right + N.r U ≤ M.r U) :
    max left right + N.r B ≤ M.r B := by
  obtain ⟨a,b⟩ := sandwich M N xs full C B U cb bu ind spans
  omega

/-- Conditional entropy multiplied by the down-step contraction factor. -/
theorem conditional (r ent projected localCost : Rat)
    (chain : ent = projected + localCost)
    (down : r * projected ≤ (r-1) * ent) :
    ent ≤ r * localCost := by
  have e : (r-1)*ent = r*projected + r*localCost - ent := by rw [chain]; grind
  rw [e] at down
  grind

/-- Evaluate the lower-tail Laplace inequality at 4 mean / size,
with the denominator cleared. -/
theorem price (s mean loss : Rat)
    (bound : 4*mean*mean ≤ s*loss + 2*mean*mean) :
    2*mean*mean ≤ s*loss := by grind

/-- Cauchy averaging across the tree is unnecessary. Each split
pays for its own children and transfers their remaining budgets. -/
theorem split (n blocks logParent logChildren cost children a : Rat)
    (le : cost ≤ a * (blocks-1 + logParent-logChildren))
    (ih : children ≤ a * (n-blocks + logChildren)) :
    cost + children ≤ a * (n-1 + logParent) := by grind

end
end LinearMatroid.FaceBudget
