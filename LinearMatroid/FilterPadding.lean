import Std

/-! Rank accounting for hiding a core from low-nullity sample reports.
The pool sizes are 2*k each. a and c count the two selected pool parts,
x counts core labels and u is their rank in the core of rank r. -/
namespace LinearMatroid.FilterPadding

def padded (k r a x u c : Nat) : Nat :=
  min (a+x+c) (min (k+u+c) (2*k+r))

theorem core (k r x u : Nat) (card : u ≤ x) (bound : u ≤ r) :
    padded k r k x u k = 2*k+u := by unfold padded; omega

theorem dual (k n r a x u c : Nat) (aa : a ≤ 2*k) (cc : c ≤ 2*k)
    (xx : x ≤ n) (rr : r ≤ n) (span : r ≤ x+u) :
    a+x+c + padded k r (2*k-a) (n-x) u (2*k-c) =
      2*k+r + padded k (n-r) c x (x+u-r) a := by
  unfold padded
  omega

/-- A pool contributing more than k/2 labels to the sample
must lose at least h+b positions to the newly revealed end. -/
def trimmed (k h b a da : Nat) := a ≤ k/2 ∨ h+b ≤ da

theorem middle (k n r a x u c h b da dc : Nat)
    (room : n+b ≤ k/2) (small : x ≤ n)
    (nullity : a+x+c ≤ padded k r a x u c + h)
    (left : trimmed k h b a da) (right : trimmed k h b c dc)
    (la : da ≤ a) (lc : dc ≤ c) :
    padded k r (a-da) x u (c-dc) = a-da+x+(c-dc) ∧
    a-da+x+b ≤ k+u ∧ a-da+x+(c-dc)+b ≤ 2*k+r := by
  unfold trimmed at *
  unfold padded at *
  omega

/-- The extra labels can be anywhere. Core rank cannot fall. -/
theorem augment (k r a x u c b i j v l : Nat)
    (small : i+j+l ≤ b) (mono : u ≤ v)
    (left : a+x+b ≤ k+u) (total : a+x+c+b ≤ 2*k+r) :
    padded k r (a+i) (x+j) v (c+l) = a+i+(x+j)+(c+l) := by
  unfold padded
  omega

/-- Each pool has at least a 1/8 hit chance at each fresh draw. -/
theorem chance (k a exposed remaining population : Nat)
    (large : k/2 < a) (budget : 8*exposed ≤ k)
    (live : a ≤ remaining+2*exposed) (size : population ≤ 2*k) :
    population ≤ 8*remaining := by omega

/-- Exponential moment of the hit count, scaled by the number of outcomes. -/
theorem moment (population hits w : Nat) (low : population ≤ 8*hits)
    (hi : hits ≤ population) :
    16*((population-hits)*(2*w)+hits*w) ≤ 15*population*(2*w) := by
  have e : (population-hits)*(2*w)+hits*w = ((population-hits)*2+hits)*w := by
    rw [Nat.add_mul,Nat.mul_assoc]
  rw [e,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end LinearMatroid.FilterPadding
