import LinearMatroid.LocalList

/-! A small dependent set or many choices for increasing projected rank.
U is the part of the basis still contracted. S consists of outsiders. -/
namespace LinearMatroid.DuelSample
open Classical Freeze
noncomputable section
variable {α : Type}

def erase (U : Mask α) (x : α) : Mask α := fun y => U y ∧ y ≠ x

def useful (M : Rank α) (U S : Mask α) (x : α) :=
  U x ∧ M.r (join (erase U x) S) = M.r (join U S)

theorem increment (M : Rank α) (U S : Mask α) (x : α)
    (mono : M.r U ≤ M.r (join U S)) (ind : M.r U = M.r (erase U x) + 1) :
    M.r (join (erase U x) S) - M.r (erase U x) =
      M.r (join U S) - M.r U + (if useful M U S x then 1 else 0) := by
  have hx : U x := by
    apply Classical.byContradiction; intro no
    have e : erase U x = U := by funext y; simp [erase]; grind
    rw [e] at ind
    omega
  have a := M.step x (join (erase U x) S)
  rw [show add x (join (erase U x) S) = join U S by
    funext y; simp [add,join,erase]; grind] at a
  simp only [useful,hx,true_and]
  split <;> omega

/-- All non-useful rows are coloops even if removed together. -/
theorem strip (M : Rank α) (U S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    M.r (join (useful M U S) S) + M.r U ≤
      M.r (join U S) + M.r (useful M U S) := by
  let D := useful M U S
  have aux (ys : List α) :
      let V : Mask α := fun x => D x ∨ (U x ∧ x ∈ ys)
      M.r (join D S) + M.r V ≤ M.r (join V S) + M.r D := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      let V : Mask α := fun z => D z ∨ (U z ∧ z ∈ ys)
      change M.r (join D S) + M.r V ≤ M.r (join V S) + M.r D at ih
      by_cases hx : U x ∧ ¬ V x
      · have eq : (fun z => D z ∨ (U z ∧ z ∈ x::ys)) = add x V := by
          funext z; simp [V,add]; grind
        have nd : ¬ D x := fun h => hx.2 (.inl h)
        have step := M.step x (join (erase U x) S)
        rw [show add x (join (erase U x) S) = join U S by
          funext y; simp [add,join,erase]; grind] at step
        have ne : M.r (join (erase U x) S) ≠ M.r (join U S) :=
          fun h => nd ⟨hx.1,h⟩
        have inc : M.r (join V S) < M.r (add x (join V S)) := by
          apply Rank.smaller (B := join (erase U x) S) _ (by
            rw [show add x (join (erase U x) S) = join U S by
              funext y; simp [add,join,erase]; grind]
            omega)
          intro y hy
          rcases hy with v | s
          · exact .inl ⟨v.elim (fun h => h.1) (fun h => h.1), by grind⟩
          exact .inr s
        rw [show add x (join V S) = join (add x V) S by
          funext y; simp [add,join,or_assoc]] at inc
        have := M.step x V
        dsimp only
        rw [eq]
        omega
      · have eq : (fun z => D z ∨ (U z ∧ z ∈ x::ys)) = V := by
          funext z; simp [V] at *; grind
        dsimp only
        rw [eq]
        exact ih
  have h := aux xs
  dsimp only at h
  rw [show (fun x => D x ∨ (U x ∧ x ∈ xs)) = U by
    funext x; simp [full,D,useful]; grind] at h
  exact h

/-- If S has 3k+1 outsiders, a small useful set would witness
nullity at least 2k+1. Size is expressed by rank on independent rows. -/
theorem many (M : Rank α) (U S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (k t : Nat)
    (sparse : ∀ D, Sub D U → M.r D ≤ t →
      M.r D + (3*k+1) ≤ M.r (join D S) + 2*k)
    (low : M.r (join U S) ≤ M.r U + k) :
    t < M.r (useful M U S) := by
  have := strip M U S xs full
  apply Nat.lt_of_not_ge
  intro small
  have := sparse (useful M U S) (fun _ h => h.1) small
  omega

/-- One fair draw multiplies the expected potential by at most
1 - t/(2d). The potential is zero once the target is reached.
u outcomes halve it or better, the others leave it unchanged. -/
theorem decay (d t u w a b : Nat) (good : t ≤ u) (hits : 2*a ≤ u*w)
    (miss : b ≤ (d-u)*w) (le : u ≤ d) :
    2*(a+b) + t*w ≤ 2*d*w := by
  have eq := Nat.sub_mul d u w
  have := Nat.mul_le_mul_right w good
  have := Nat.mul_le_mul_right w le
  rw [Nat.mul_assoc 2 d w]
  omega

end
end LinearMatroid.DuelSample
