import LinearMatroid.ProductGrid
import LinearMatroid.AnchorInformation

namespace LinearMatroid.ArrowCut
open ProductGrid
variable {α : Type}

/-- A true loser that enters the rounded basis must pass the last
unfixed member of its fundamental circuit. Protected comparisons
may come from any public partial order. -/
theorem crosses {M : Rank α} (w u lower : α → Nat) (x y : α)
    (support fixed : Mask α)
    (early : ∀ i, u i ≤ w i)
    (floor : lower x ≤ u x)
    (old : ∀ i, support i → w i < w x)
    (kept : ∀ i, support i → fixed i → u i < u x)
    (blocks : Sub support (before u x (u x)) → ¬wins M u x (u x))
    (latest : ∀ i, support i → ¬fixed i → w i ≤ w y)
    (mem : support y) (new : wins M u x (u x)) :
    lower x ≤ w y ∧ w y < w x := by
  refine ⟨?_, old y mem⟩
  apply Nat.le_of_not_lt
  intro h
  apply blocks _ new
  intro i hi
  have ne : i ≠ x := by
    intro eq
    subst i
    exact Nat.lt_irrefl _ (old _ hi)
  refine ⟨ne, ?_⟩
  by_cases p : fixed i
  · exact kept i hi p
  · have := latest i hi p
    have := early i
    omega

/-- When the gap for this row is light, the opposite side can
guess its reply from the number of earlier anchors at the partner. -/
theorem guess (slot partner low high : Nat)
    (lo : low ≤ partner) (hi : partner ≤ slot) (endpt : slot ≤ high)
    (report : Nat → Nat)
    (constant : ∀ j, low ≤ j → j ≤ high → report j = report low) :
    report partner = report slot := by
  rw [constant partner lo (by omega), constant slot (by omega) endpt]

/-- Total sizes, true errors, crowded hits and separated light hits
in common units. K includes all potential increases per unit volume.
The estimate allows fallback leaves of any size at the depth cap. -/
theorem volume (n V E B L I K h m : Nat)
    (repair : 48*V ≤ 48*n + 37*V + 912*E)
    (loss : E ≤ B + L)
    (crowd : 1024*B ≤ V)
    (info : m*L ≤ h*(I + K*V))
    (scale : 1024*(h*K) ≤ m)
    (one : 1 ≤ K) (positive : 0 < h) :
    V ≤ 8*n + I := by
  have a := Nat.mul_le_mul_right L scale
  rw [Nat.mul_assoc 1024, Nat.mul_assoc h] at a
  rw [Nat.mul_left_comm 1024 h] at a
  have b := Nat.le_of_mul_le_mul_left (Nat.le_trans a info) positive
  by_cases bad : 8*n + I < V
  · have lt : V + I < 1024*L := by omega
    have t := Nat.mul_lt_mul_of_pos_left lt one
    rw [Nat.mul_add, Nat.mul_left_comm K 1024] at t
    have := Nat.mul_le_mul_right I one
    omega
  · omega
end LinearMatroid.ArrowCut
