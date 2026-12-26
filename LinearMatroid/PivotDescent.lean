import Std

namespace LinearMatroid.PivotDescent

-- Coordinate potential includes a linear term to pay for downward steps.
def pot (a b : Int) := (a - b)^2 + a

theorem up (a b D : Int) (ha : a ≤ D) (hb : b ≤ D) :
    pot (min D (a+3)) b - 6*(a-b) ≤ pot a b + 12 := by
  unfold pot
  by_cases h : D ≤ a+3
  · rw [Int.min_eq_left h]
    have := Int.mul_nonneg (show 0 ≤ a+3-D by omega) (show 0 ≤ a+3+D-2*b by omega)
    grind
  · rw [Int.min_eq_right (by omega)]
    grind

theorem down (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pot (max 0 (a-1)) b + 2*(a-b) ≤ pot a b := by
  unfold pot
  by_cases h : 1 ≤ a
  · rw [Int.max_eq_right (by omega)]
    grind
  · have : a = 0 := by omega
    subst a
    rw [Int.max_eq_left (by decide)]
    omega

-- One edge's contribution to expected victim charges after pairing directions.
theorem edge (a b c d D width mass : Int) (hm : 0 ≤ mass)
    (h : D ≤ c+d) (gap : width ≤ 2*(D-a-b)) :
    2 * width * mass ≤ 4 * ((c-a)+(d-b)) * mass := by
  apply Int.mul_le_mul_of_nonneg_right _ hm
  omega

-- All expectations scaled by a common denominator.
theorem step (before after excess debit repair victims opt : Int)
    (move : after + 2*excess + 8*debit ≤ before + 12*victims)
    (pay : repair ≤ 4*debit) (load : victims ≤ 2*opt) :
    after + 2*(excess + repair) ≤ before + 24*opt := by omega

theorem telescope (p : Nat → Int) (cost : Int) (n : Nat)
    (h : ∀ i < n, p (i+1) + cost ≤ p i) :
    p n + (n : Int)*cost ≤ p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := ih (fun i hi => h i (by omega))
    have v := h n (by omega)
    push_cast
    grind

theorem ratio (D best opt : Int) (hD : 0 < D)
    (h : D^2 * (2*D*(best-opt) - 24*opt) ≤ D^2*opt) :
    2*D*best ≤ (2*D+25)*opt := by
  have hp := Int.mul_pos hD hD
  have t : 2*D*(best-opt) - 24*opt ≤ opt := by
    apply Classical.byContradiction
    intro bad
    have := Int.mul_lt_mul_of_pos_left (show opt < 2*D*(best-opt) - 24*opt by omega) hp
    grind
  grind

theorem margin (r rows keys matching : Int) (h : 4*(rows+keys) ≤ 5*matching)
    (s : 3*matching ≤ 2*r) : r ≤ 6*((r-rows)-keys) := by omega

end LinearMatroid.PivotDescent
