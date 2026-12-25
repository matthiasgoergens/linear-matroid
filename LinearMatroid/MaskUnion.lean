import Std

/-! Rational probability estimates for amplifying rare mask bits. -/
namespace LinearMatroid.MaskUnion

theorem lower (x : Rat) (h : 0 ≤ x) (n : Nat) :
    1 - (n : Rat)*(1-x) ≤ x^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih h
    have b := Rat.mul_nonneg (show (0 : Rat) ≤ (n : Rat) by grind)
      (show 0 ≤ (1-x)*(1-x) by
        by_cases hx : x ≤ 1
        · exact Rat.mul_nonneg (by grind) (by grind)
        · have := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ x-1 by grind)
          grind)
    rw [Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

theorem gap (x v : Rat) (h : 0 ≤ x) (hv : 0 ≤ v) (n : Nat) :
    ((n : Rat)+1)*v*x^n ≤ (x+v)^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ x+v by grind)
    have b := Rat.mul_nonneg (show (0 : Rat) ≤ (n : Rat)+1 by grind)
      (Rat.mul_nonneg (Rat.mul_nonneg hv hv) (Rat.pow_nonneg (n := n) h))
    rw [Rat.pow_succ (x+v) (n+1), Rat.pow_succ x (n+1), Rat.natCast_add,
        show ((1 : Nat) : Rat) = 1 by decide]
    rw [Rat.pow_succ x n] at a ⊢
    grind

/-- k=n+1 copies. v is the original mean conditional variance.
The left factor λ is kept explicit to avoid division. -/
theorem amplify (p v β lam : Rat) (n : Nat)
    (hp : 0 ≤ p ∧ p ≤ 1/2) (hv : 0 ≤ v ∧ v ≤ p)
    (few : 4*(n : Rat)*p ≤ 1) (many : 1 ≤ 16*lam*((n : Rat)+1))
    (base : β ≤ 2*v) (pos : 0 ≤ lam) :
    β ≤ 64*lam*((1-p)^(n+1)-(1-p-v)^(n+1)) := by
  have nn : 0 ≤ 1-p-v := by grind
  have nv := Rat.mul_le_mul_of_nonneg_left hv.2 (show (0 : Rat) ≤ (n : Rat) by grind)
  have l := lower _ nn n
  have hl : 1 ≤ 2*(1-p-v)^n := by grind
  have g := gap _ _ nn hv.1 n
  rw [show 1-p-v+v = 1-p by grind] at g
  have t := Rat.mul_le_mul_of_nonneg_left hl
    (Rat.mul_nonneg (show (0 : Rat) ≤ (n : Rat)+1 by grind) hv.1)
  have w := Rat.mul_le_mul_of_nonneg_left
    (show ((n : Rat)+1)*v ≤ 2*((1-p)^(n+1)-(1-p-v)^(n+1)) by grind) pos
  have z := Rat.mul_le_mul_of_nonneg_left many hv.1
  grind

end LinearMatroid.MaskUnion
