import LinearMatroid.ShoreAnchors

/-! Updating a projected slack table by changing one forecast bit. -/
namespace LinearMatroid.ShoreFlips
open SwapComponents ProjectedShore
variable {α : Type} {M : Rank α} {P : α → α → Prop} {S W : Mask α}
  {x w : α} {u : α → Nat}

open Classical in
/-- At one trace, flipping a zero to one lowers the minimum by one
precisely when the greatest old minimiser contains the label. -/
theorem change (s : Mask α → Int) (allowed : Mask α → Prop)
    (A B : Mask α) (x : α) (a : allowed A) (b : allowed B)
    (least : ∀ T, allowed T → s A ≤ s T)
    (greatest : ∀ T, allowed T → s T = s A → Sub T A)
    (new : ∀ T, allowed T →
      s B - (if B x then 1 else 0) ≤ s T - (if T x then 1 else 0)) :
    s B - (if B x then 1 else 0) = s A - (if A x then 1 else 0) := by
  apply Int.le_antisymm (new A a)
  have h := least B b
  by_cases e : s B = s A
  · have := greatest B b e x
    split <;> split <;> grind
  · split <;> split <;> omega

theorem owner (D I : Mask α) (maximal : D w)
    (last : ∀ z, D z → z = w ∨ P z w) (i : ideal P I) :
    Sub D I ↔ I w :=
  ⟨fun h => h w maximal, fun h z d => (last z d).elim (fun e => e.symm ▸ h)
    (fun p => i z w p h)⟩

/-- The marginal at S is unchanged by adjoining B inside a modular pair.
The two inequalities are submodularity at S,B and S+B+x,A respectively. -/
theorem transfer (A B : Mask α)
    (modular : M.r A + M.r B = M.r (cap A B) + M.r (cup A B))
    (low : M.r (cap A B) + M.r (cup S B) ≤ M.r S + M.r B)
    (high : M.r (add x S) + M.r (cup A B) ≤ M.r (add x (cup S B)) + M.r A)
    (lose : M.r (add x (cup S B)) = M.r (cup S B)) :
    M.r (add x S) = M.r S := by
  have := M.step x S
  omega

/-- At a common pivot, the order x,w after S makes w lose. -/
theorem possible (d : drops M S w x) : M.r (add w (add x S)) = M.r (add x S) := by
  have a := M.step w S
  have b := M.step w (add x S)
  rw [show add w (add x S) = add x (add w S) by funext z; unfold add; grind] at b ⊢
  unfold drops at d
  omega

/-- If the pivot is forced before x and S contains every possible
earlier cover label, w wins on every remaining extension. -/
theorem permanent (xs : List α) (ord : order P xs) (full : ∀ z, z ∈ xs)
    (cov : FreeShore.covers M P W) (out : ¬ W x)
    (ok : valid P u) (i : ideal P S) (ax : avail P S x)
    (d : drops M S w x) (early : u w < u x)
    (cover : ∀ z, W z → u z < u w → S z) : win M u w := by
  let A : Mask α := fun z => u z < u w
  let T : Mask α := cup S A
  have j : ideal P T := fun _ _ p h =>
    h.imp (i _ _ p) (fun e => Nat.lt_trans (ok.2 _ _ p) e)
  have tx : avail P T x :=
    ⟨fun h => h.elim ax.1 (Nat.lt_asymm early),fun z p => Or.inl (ax.2 z p)⟩
  have eq : ∀ y, edge M P x y → (S y ↔ T y) := fun y e =>
    ⟨Or.inl,fun h => h.elim id (cover y ((cov x y e).resolve_left out))⟩
  have live := (local_decision (fun z p => Nat.lt_irrefl _ (ok.2 z z p))
    xs ord full x S T i ax j tx eq).mp d.1
  have dep := M.diminish x (add w S) (add w T) (fun _ h => h.imp_right Or.inl)
  have mono := (M.step w (add x T)).1
  rw [show add w (add x T) = add x (add w T) by funext z; unfold add; grind] at mono
  apply Rank.smaller (B := T) (fun _ h => Or.inr h)
  have e := d.2
  omega

end LinearMatroid.ShoreFlips
