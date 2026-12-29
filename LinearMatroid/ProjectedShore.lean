import LinearMatroid.FreeShore

/-! Local witnesses after minimising reference slack on a cover. -/
namespace LinearMatroid.ProjectedShore
open SwapComponents
variable {α : Type} {R : α → α → Prop} {M : Rank α}
  {S : Mask α} {x y w : α}

def drops (M : Rank α) (S : Mask α) (w x : α) :=
  M.r S < M.r (add x S) ∧ M.r (add x (add w S)) = M.r (add w S)

/-- A common dropping step for two available keys witnesses a forbidden edge. -/
theorem collision (legal : ideal R S) (ax : avail R S x) (ay : avail R S y)
    (ne : x ≠ y) (dx : drops M S w x) (dy : drops M S w y) : edge M R x y := by
  have p := M.step w S
  have t := M.diminish x (add w S) (add y (add w S)) (fun _ h => Or.inr h)
  have u := (M.step w (add x (add y S))).1
  rw [show add w (add x (add y S)) = add x (add y (add w S)) by
    funext z; unfold add; grind] at u
  refine ⟨ne,S,legal,ax,ay,?_⟩
  unfold drops at *
  omega

theorem unique (W : Mask α) (cov : FreeShore.covers M R W)
    (legal : ideal R S) (ax : avail R S x) (ay : avail R S y)
    (ox : ¬ W x) (oy : ¬ W y)
    (dx : drops M S w x) (dy : drops M S w y) : x = y := by
  apply Classical.byContradiction
  intro ne
  exact (cov x y (collision legal ax ay ne dx dy)).elim ox oy

/-- A forecast loser cannot be present in a minimiser if removable
with a positive increment. -/
theorem omitted (score : Mask α → Int) (A : Mask α) (z : α)
    (shift : score (add z A) - score A = (M.r (add z A) : Int) - M.r A)
    (optimal : score (add z A) ≤ score A) :
    M.r (add z A) = M.r A := by
  have := M.step z A
  omega

/-- Adding an available forecast loser outside the greatest minimiser
strictly raises the rank. -/
theorem live (score : Mask α → Int) (A : Mask α) (z : α)
    (shift : score (add z A) - score A = (M.r (add z A) : Int) - M.r A)
    (strict : score A < score (add z A)) :
    M.r A < M.r (add z A) := by omega

/-- The W-prerequisites of a key in a union/intersection-closed
family are exactly the conditions for inclusion in a greatest lift. -/
theorem belongs (T : Mask α → Mask α) (W : Mask α) (x : α)
    (least : Mask α) (lx : least x)
    (minimal : ∀ I, T I x → Sub least (T I))
    (trace : ∀ I y, W y → T I y → I y)
    (greatest : ∀ I, (∀ y, W y → least y → I y) → Sub least (T I))
    (I : Mask α) :
    T I x ↔ ∀ y, W y → least y → I y := by
  exact ⟨fun h y hy m => trace I y hy (minimal I h y m),
         fun h => greatest I h x lx⟩

end LinearMatroid.ProjectedShore
