import LinearMatroid.PooledRows

/-! Splitting support queries by the last date of each row and charging
the cost of not recovering all large projected supports. -/
namespace LinearMatroid.CellScreen
open HiddenFrame
variable {α : Type}

/-- In a prefix quotient use one representative of each parallel class.
The support T relative to this basis is characterised by span on the
basis subsets. Forcing all other cells leaves precisely its local part. -/
theorem localSupport (M : Rank α) (B C T : Mask α) (x : α)
    (inside : Sub T B)
    (test : ∀ Y, Sub Y B → (Sp M Y x ↔ Sub T Y))
    (Y : Mask α) (inc : Sub Y B) :
    Sp M (fun y => Y y ∨ (B y ∧ ¬ C y)) x ↔ Sub (fun y => T y ∧ C y) Y := by
  rw [test _ (by unfold Sub at *; grind)]
  unfold Sub at *
  grind

/-- A missed nonlocal column has two distinct earlier active competitors
on the same date, even if their other witnesses differ. -/
theorem missed {p : α → Nat} {x u v : α} {d : Nat}
    (active : p x < d) (first : p u < p x) (second : p v < p x)
    (diff : u ≠ v) :
    p u < d ∧ p v < d ∧ [u,v,x].Nodup := by
  have ux : u ≠ x := by intro h; subst u; omega
  have vx : v ≠ x := by intro h; subst v; omega
  simp [diff, ux, vx]
  omega

/-- In one cell: lost is the number of forced columns charged here.
Each loses at least one incidence. Two other incidences are available
from the first two positive nonlocal columns or from a wide column's
own surplus. -/
theorem localBill {lost total rest free : Nat}
    (decrease : rest + lost ≤ total) (witness : lost > 0 → free + lost ≤ total) :
    2*lost + (rest - free) ≤ 2*(total - free) := by omega

/-- Sum of charges and residual excess. -/
theorem bill (cells : List (Nat × Nat × Nat × Nat))
    (ok : ∀ c ∈ cells, c.2.2.1 + c.1 ≤ c.2.1 ∧
      (c.1 > 0 → c.2.2.2 + c.1 ≤ c.2.1)) :
    2 * (cells.map (·.1)).sum + (cells.map (fun c => c.2.2.1 - c.2.2.2)).sum ≤
      2 * (cells.map (fun c => c.2.1 - c.2.2.2)).sum := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    have h := ok c (by simp)
    have l := localBill h.1 h.2
    specialize ih (fun d hd => ok d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons]
    omega

end LinearMatroid.CellScreen
