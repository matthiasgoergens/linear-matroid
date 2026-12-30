import LinearMatroid.LastBit
import LinearMatroid.Posterior

/-! Counting residual variance by occupied leaves of an adaptive tree.
All masses below are counts of rows, with the normalisation deferred. -/
namespace LinearMatroid.RowVariance
open LastBit

/-- Twice the unordered disagreement count for one bit is the
ordered pair count. Rescale to get its contribution to variance. -/
theorem disagreement (u ones p : Rat) (hp : ones = u*p) :
    2*ones*(u-ones) = 2*u*u*Posterior.var p := by
  unfold Posterior.var
  rw [hp]
  grind

/-- In a leaf of u distinct rows, outside e exceptional rows each
ordered off-diagonal pair disagrees on at least twice v labels.
The loss per exceptional row after normalising is at most 2v. -/
theorem suffixLeaf (u e v variance : Rat)
    (pos : 0 < u) (nn : 0 ≤ v) (ne : 0 ≤ e)
    (pairs : 2*(u-e)*(u-e-1)*v ≤ 2*u*u*variance) :
    (u-1)*v ≤ u*variance + 2*e*v := by
  have := Rat.mul_nonneg (Rat.mul_nonneg ne ne) nn
  have := Rat.mul_nonneg ne nn
  apply Classical.byContradiction
  intro h
  have := Rat.mul_pos pos (show 0 < (u-1)*v - (u*variance+2*e*v) by grind)
  grind

/-- The reverse bound uses at most 2ue exceptional ordered pairs.
Here cap bounds half the distance of any two rows. -/
theorem suffixUpper (u e v cap variance : Rat)
    (pos : 0 < u)
    (pairs : 2*u*u*variance ≤ 2*u*(u-1)*v + 4*u*e*cap) :
    u*variance ≤ (u-1)*v + 2*e*cap := by
  apply Classical.byContradiction
  intro h
  have := Rat.mul_pos pos (show 0 < u*variance - ((u-1)*v+2*e*cap) by grind)
  grind

variable {α β : Type}

/-- A bill for the exceptional rows. A certified bound at a leaf
can be summed even when different children stop at different times. -/
inductive Bill (v : Rat) (risk : List α → Rat) :
    Tree α β → List α → Rat → Prop where
  | leaf (b : β) (xs : List α) (loss : Rat)
      (bound : ((xs.length : Rat) - (if xs.isEmpty then 0 else 1))*v ≤
        risk xs + loss) : Bill v risk (.stop b) xs loss
  | fork (q : α → Bool) (l r xs a b) :
      Bill v risk l (xs.filter q) a →
      Bill v risk r (xs.filter (fun x => !q x)) b →
      Bill v risk (.ask q l r) xs (a+b)

def total (f : List α → Rat) : Tree α β → List α → Rat
  | .stop _, xs => f xs
  | .ask q l r, xs => total f l (xs.filter q) + total f r (xs.filter (fun x => !q x))

def occupied (xs : List α) : Rat := if xs.isEmpty then 0 else 1

private theorem lengths (q : α → Bool) (xs : List α) :
    (xs.filter q).length + (xs.filter (fun x => !q x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x ys ih => cases h : q x <;> simp [h] <;> omega

theorem transfer {v loss : Rat} {risk : List α → Rat} {t : Tree α β}
    {xs : List α} (bill : Bill v risk t xs loss) :
    ((xs.length : Rat) - total occupied t xs)*v ≤ total risk t xs + loss := by
  induction bill with
  | leaf b xs loss h => exact h
  | fork q l r xs a b _ _ hl hr =>
    have counts : ((xs.filter q).length : Rat) +
        ((xs.filter (fun x => !q x)).length : Rat) = (xs.length : Rat) := by
      rw [← Rat.natCast_add]
      rw [lengths]
    simp only [total]
    rw [← counts]
    grind

end LinearMatroid.RowVariance
