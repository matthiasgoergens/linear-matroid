import Std

/-! Tight sets in a truncated sum with two banks of auxiliary keys.
Integer weights on a summand also handle rationals after clearing
denominators. The arguments below only use the tight-set equations. -/

namespace LinearMatroid.ExtremeExtension

/-- If a sum attains an additive upper bound then each term attains it.
Also applies to the upper bound by the value at the full set. -/
theorem tight (x y a b : Int) (hx : x ≤ a) (hy : y ≤ b)
    (h : x+y = a+b) : x = a ∧ y = b := by omega

/-- A(t) and B(t) denote values of representatives of total weight t.
Compare a saturated set using A(t+1) with one using A(t) and the
distinguished unit. The B part is identical. -/
theorem scale (R : Nat) (A B : Nat → Int) (top unit : Int)
    (zero : A 0 = 0)
    (fill : ∀ t, t ≤ R → A t + B (R-t) = top)
    (step : ∀ t, t < R → A t + unit + B (R-(t+1)) = top) :
    ∀ t, t ≤ R → A t = (t : Int)*unit := by
  intro t
  induction t with
  | zero => simp [zero]
  | succ t ih =>
    intro ht
    have h := fill (t+1) ht
    have s := step t ht
    have p := ih (by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- A query of mass t that fills the quota against the complementary
representative inherits the same scale. -/
theorem recover (R t : Nat) (A B : Nat → Int) (top unit x : Int)
    (zero : A 0 = 0)
    (fill : ∀ k, k ≤ R → A k + B (R-k) = top)
    (step : ∀ k, k < R → A k + unit + B (R-(k+1)) = top)
    (ht : t ≤ R) (query : x + B (R-t) = top) :
    x = (t : Int)*unit := by
  have a := scale R A B top unit zero fill step t ht
  have b := fill t ht
  omega

/-- Once the old part and the bank singleton values are calibrated,
the smaller upper bound is tight on every mixed query. -/
theorem mixed (R old added : Nat) (x unit : Int)
    (below : old + added ≤ R →
      x = (old : Int)*unit + (added : Int)*unit)
    (above : R ≤ old + added → x = (R : Int)*unit) :
    x = (min R (old+added) : Nat) * unit := by
  rcases Nat.le_total R (old+added) with h|h
  · rw [Nat.min_eq_left h, above h]
  · rw [Nat.min_eq_right h, below h, Int.natCast_add, Int.add_mul]

/-- A common rank cap cannot increase the larger of the two
one-sided losses. With unequal caps charge only their difference.
If x and y are capped totals, strict inequality x < a means the
first stream lost mass, so its positive loss could have grown only
if the other stream also lost mass. -/
theorem cap (a b x y u v p n P N : Int)
    (xu : x = min a u) (yv : y = min b v)
    (balance : p-n = x-y)
    (left : x = a → n ≤ N)
    (right : y = b → p ≤ P) (firstCut : p ≤ P ∨ n ≤ N) :
    max p n ≤ max P N + max (u-v) (v-u) := by
  omega

end LinearMatroid.ExtremeExtension
