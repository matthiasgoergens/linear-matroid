import LinearMatroid.SurplusGame
import LinearMatroid.HiddenFrame

/-! Distinct projected losses from overlapping witnesses. -/
namespace LinearMatroid.PaidTrees
open Classical HiddenFrame LocalOrder StrictGame Freeze
noncomputable section
variable {α : Type}

/-- Winners in D are displaced or survive in the projection. -/
theorem displaced (M : Rank α) (C D : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    tally (fun x t => D x ∧ takeItem M allItems x t) xs ≤
      M.r C + tally (fun x t => D x ∧ pick M C (rest C) x t) xs := by
  let G := takeItem M allItems
  let F := pick M C (rest C)
  have h (ys : List α) : tally (fun x t => D x ∧ G x t) ys + tally F ys ≤
      tally G ys + tally (fun x t => D x ∧ F x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have l : F x t → G x t := lift M C x t
      simp only [tally]
      grind
  have a := total M C (rest C) xs
  rw [show pool C (rest C) xs = seen allItems xs by
    funext x; simp [pool,seen,rest,full,allItems,Classical.em], ← greedy_rank] at a
  have b := h xs
  unfold G F at b
  omega

/-- Leaf-first order. A vertex restores its parent edge from
    the background and the edges already restored. -/
def restores (M : Rank α) (A : Mask α) : List α → α → Prop
  | [], x => Sp M A x
  | b :: bs, x => Sp M A b ∧ restores M (add b A) bs x

theorem eliminate {M : Rank α} {A : Mask α} {bs : List α} {x : α}
    (h : restores M A bs x) : Sp M A x := by
  induction bs generalizing A with
  | nil => exact h
  | cons b bs ih => exact substSpan (ih h.2) h.1

/-- A is cheaper than x, U the minimal unpaid support disjoint from x.
    The maximum y of x and U is spanned by its cheaper prefix Y. -/
theorem nominate {M : Rank α} {A U Y : Mask α} {bs : List α} {x y : α}
    (tree : restores M (join A U) bs x) (outside : ¬U x)
    (minimal : ∀ b, U b → ¬Sp M (fun z => A z ∨ (U z ∧ z ≠ b)) x)
    (candidate : y = x ∨ U y)
    (cheap : Sub A Y) (other : ∀ z, U z → z ≠ y → Y z)
    (root : x ≠ y → Y x) : Sp M Y y := by
  have h := eliminate tree
  by_cases eq : x = y
  · subst y
    exact up h (by unfold Sub join at *; grind)
  have u : U y := candidate.resolve_left (Ne.symm eq)
  exact up (exch (up h (by unfold Sub join add; grind)) (minimal y u))
    (by unfold Sub add at *; grind)

theorem roundBound (vertices paid active fresh remaining : Nat)
    (balance : paid + active = vertices)
    (next : paid + fresh + remaining = vertices)
    (twice : active ≤ 2*fresh) : 2*remaining ≤ active := by omega

end
end LinearMatroid.PaidTrees
