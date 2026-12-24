import LinearMatroid.PivotGain

/-! Localising a comparison with a pivot. For the analysis only,
contract the winners outside an arbitrary neighbourhood. -/
namespace LinearMatroid.LocalSignal
open Freeze Posterior
variable {α : Type}

/-- P is a cheap prefix, F the frozen winners outside the neighbourhood.
The rank increment on its local part X = P ∩ A is the number of local
winners in P. The lower bound uses independence of the winners and the
upper bound uses rank submodularity. -/
theorem residual (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P F X : Mask α) (localCount : Nat)
    (inside : Sub X P)
    (tight : M.r P = M.r (fun x => P x ∧ F x) + localCount)
    (indep : M.r F + localCount ≤ M.r (join F X)) :
    M.r (join F X) = M.r F + localCount := by
  have sm := rankSubmod M xs full P F
  have le := dr M xs full (A := join F X) (B := join P F)
    (fun x h => h.elim (fun a => Or.inr a) (fun b => Or.inl (inside x b)))
    (join P F)
  have eq : join (join F X) (join P F) = join P F := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (fun u => u.elim Or.inr (fun b => Or.inl (inside x b))) id,
      Or.inr⟩
  rw [eq,show join (join P F) (join P F) = join P F by
    funext x; simp [join]] at le
  omega

/-- u counts local winners below the pivot, z the price of those
predecessors (including nonwinners), b the pivot price. The same
defect bound d applies at both prefixes. -/
theorem pivot (u z b w d : Rat)
    (bit : w = 0 ∨ w = 1)
    (before : z ≤ u + d)
    (after : z + b ≤ u + w + d) :
    b*(1-w) - d ≤ u-z := by
  rcases bit with h|h <;> subst w <;> grind

/-- The price shortfall on a residual subset is a drop of the slack
function on adjoining that subset to the frozen set. -/
theorem drop (f x rf rfx : Rat) :
    x - (rfx-rf) = (rf-f) - (rfx-(f+x)) := by grind

/-- Under duality, complementing the local set shifts all shortfalls
by the same constant. r and p are the local rank and total price. -/
theorem reverse (r p px rcomp size : Rat) :
    (size-px) - (size + rcomp - r) = (p-px) - rcomp + (r-p) := by grind

/-- A single pair with fair marginals. Local ranks 0 and 2 incur
defects 1 and 0 respectively. Rank 1 with no loops also costs zero. -/
theorem pair (bad g : Rat)
    (bound : 1/4 - bad ≤ g) (small : bad ≤ 1/4) :
    4*(1/4-bad)*(1/4-bad) ≤ 4*g*g := by
  have h := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ 1/4-bad by grind)
  have l := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ g by grind)
  grind

end LinearMatroid.LocalSignal
