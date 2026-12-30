import LinearMatroid.FaceBudget

/-! Boundary losses for a randomly shifted dyadic grid.
Long-gap basis diameters are charged separately. -/
namespace LinearMatroid.HiddenGrid

def fee (g L : Rat) := if L ≤ g then 2*L else 2*g*g/L

def credit (g L : Rat) := if L ≤ g then 2*L else 6*g - 4*g*g/L

theorem step (g L : Rat) (hg : 0 ≤ g) (hl : 0 < L) :
    credit g L + fee g L ≤ credit g (2*L) := by
  have h2 : 0 < 2*L := by grind
  have a : (4*g*g/L)*L = 4*g*g := Rat.div_mul_cancel (by grind)
  have b : (4*g*g/(2*L))*(2*L) = 4*g*g := Rat.div_mul_cancel (by grind)
  have c : (2*g*g/L)*L = 2*g*g := Rat.div_mul_cancel (by grind)
  unfold credit fee
  split
  · split
    · grind
    · apply Rat.le_of_mul_le_mul_right _ hl
      have := Rat.mul_nonneg (show 0 ≤ g-L by grind) (show 0 ≤ 2*L-g by grind)
      grind
  · split
    · grind
    · apply Rat.le_of_mul_le_mul_right _ hl
      grind

def bill (g L : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => fee g L + bill g (2*L) k

theorem bound (g L : Rat) (k : Nat) (hg : 0 ≤ g) (hl : 0 < L) :
    credit g L + bill g L k ≤ 6*g := by
  induction k generalizing L with
  | zero =>
    simp only [bill, credit]
    split
    · grind
    have : 0 ≤ 4*g*g/L :=
      by
        apply Rat.le_of_mul_le_mul_right _ hl
        rw [Rat.div_mul_cancel (by grind)]
        have := Rat.mul_nonneg hg hg
        grind
    grind
  | succ k ih =>
    have := ih (2*L) (by grind)
    have := step g L hg hl
    rw [bill]
    grind

theorem total (gs : List Nat) (L : Rat) (k : Nat) (hl : 0 < L) :
    (gs.map (fun (g : Nat) => bill g L k)).sum ≤ 6 * (gs.sum : Rat) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg : (0:Rat) ≤ g := by grind
    have t := bound g L k hg hl
    have c : 0 ≤ credit g L := by
      unfold credit
      split
      · grind
      apply Rat.le_of_mul_le_mul_right _ hl
      have a : (4*(g:Rat)*g/L)*L = 4*(g:Rat)*g := Rat.div_mul_cancel (by grind)
      have := Rat.mul_nonneg hg (show 0 ≤ L - g by grind)
      have := Rat.mul_nonneg hg hg
      grind
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add]
    grind

end LinearMatroid.HiddenGrid
