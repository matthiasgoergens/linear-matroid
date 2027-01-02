import LinearMatroid.ExchangeViews
import LinearMatroid.ForecastChain

/-! A failed split supplies many simultaneous rare forecasts. -/
namespace LinearMatroid.CubeSearch
open ExchangeViews

/-- All orders counted by a successful decoder receive the boost.
The representation of each order may be chosen separately. -/
theorem tail {α : Type} (xs : List α) (mass final : α → Nat)
    (b h s W : Nat) (boost : ∀ x ∈ xs, mass x * (2^b)^h ≤ final x)
    (budget : total xs final ≤ 2^(17*s) * W) :
    total xs mass * 2^(b*h) ≤ 2^(17*s) * W := by
  rw [Nat.pow_mul, ← scale]
  exact Nat.le_trans (mono xs _ _ boost) budget

theorem coverage (s q small late hits : Nat)
    (chain : 32*q ≤ s) (groups : 64*small ≤ 9*s)
    (suffix : 16*late ≤ s) (cover : s ≤ q+small+late+hits) :
    3*s ≤ 4*hits := by omega

theorem exponent (b s h : Nat) (large : 128 ≤ b) (hits : 3*s ≤ 4*h) :
    b*s + 2*(17*s) ≤ 2*(b*h) := by
  have a := Nat.mul_le_mul_left b hits
  have c := Nat.mul_le_mul_right s large
  simp only [Nat.mul_left_comm b 3, Nat.mul_left_comm b 4] at a
  omega

/-- Under a product law each further list pays the same exponent. -/
theorem rectangles (xs : List (Nat × Nat)) (D : Nat)
    (each : ∀ x ∈ xs, D * x.1 ≤ x.2) :
    D^xs.length * (xs.map Prod.fst).prod ≤ (xs.map Prod.snd).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons]
    rw [Nat.mul_comm (D^xs.length), Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (each x (by simp)) (ih fun y h => each y (by simp [h]))

/-- Multiply exponents by eight to avoid rounding. Charge every minor,
mask tuple and report transcript, and allow a likelihood ratio. -/
theorem unionBound (n s b k : Nat) (size : 8*n ≤ k*s)
    (many : 8 ≤ k) (large : 128 ≤ b) :
    8*(3*n + k*s + (b+1)*s + b*n) + b*(k*s) ≤ 4*(b*(k*s)) := by
  have a := Nat.mul_le_mul_left b size
  have c := Nat.mul_le_mul_right (k*s) large
  have d := Nat.mul_le_mul_left b (Nat.mul_le_mul_right s many)
  have e := Nat.mul_le_mul_right s many
  rw [Nat.mul_left_comm b 8] at a d
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Geometric depth discount compensates for a linear depth factor. -/
theorem depth (j : Nat) :
    64*(j+1) + 63*64*(j+1+64) ≤ 64*64*(j+64) := by omega

end LinearMatroid.CubeSearch
