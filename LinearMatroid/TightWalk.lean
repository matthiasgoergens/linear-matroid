import Std

/-! Algebra for the coupling of independent coins and a walk on an
answer-preserving polytope. -/
namespace LinearMatroid.TightWalk

/-- In an active direction a nonnegative affine slack at zero must
have slope zero if both displacements are feasible. -/
theorem flat (d e : Rat) (pos : 0 < e) (up : 0 ≤ e*d)
    (down : e*d ≤ 0) : d = 0 := by
  have h : e*d = 0 := by grind
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (show e*d ≤ e*0 by grind) pos) (Rat.le_of_mul_le_mul_left (show e*0 ≤ e*d by grind) pos)

/-- P may be membership of a row in the span of the chain rows.
At a cover a < b either x is below a or x join a = b. In the
second case the row at x follows from x meet a, a and b. -/
theorem extend {α : Type} (le : α → α → Prop) (meet join : α → α → α)
    (P : α → Prop) (a b : α) (ha : P a) (hb : P b)
    (below : ∀ x, le x a → P x)
    (cover : ∀ x, le x b → le x a ∨ join x a = b)
    (low : ∀ x, le (meet x a) a)
    (modular : ∀ x, P (meet x a) → P a → P (join x a) → P x) :
    ∀ x, le x b → P x := by
  intro x hx
  rcases cover x hx with l|r
  · exact below x l
  · exact modular x (below _ (low x)) ha (r.symm ▸ hb)

/-- Choose between steps +a and -b with probabilities b/(a+b)
and a/(a+b). Any affine observable is preserved in expectation. -/
theorem fair (x d a b : Rat) :
    b*(x+a*d) + a*(x-b*d) = (a+b)*x := by grind

/-- The conditional squared displacement increment in direction d
is a*b*d^2, with no cross term against the previous displacement. -/
theorem energy (x d a b : Rat) :
    b*((x+a*d)*(x+a*d)) + a*((x-b*d)*(x-b*d)) =
    (a+b)*(x*x+a*b*(d*d)) := by grind

/-- Dyadic stage: multiplying by the lower bound for the remaining
mass clears the denominator in the leverage estimate. -/
theorem stage (mass spent k loss : Rat) (pos : 0 < mass)
    (hk : 0 ≤ k) (budget : spent ≤ mass)
    (bound : mass*loss ≤ 2*k*spent) : loss ≤ 2*k := by
  apply Rat.le_of_mul_le_mul_left _ pos
  have h := Rat.mul_le_mul_of_nonneg_left budget hk
  grind

end LinearMatroid.TightWalk
