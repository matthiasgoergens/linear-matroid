import LinearMatroid.FieldReports

/-! Hidden affine fibres. Work in exact counts. At even dimension
2u the middle binomial count obeys (u+1) C' = (4u+2) C. -/
namespace LinearMatroid.HiddenFibres

theorem peak (C : Nat → Nat) (base : C 0 = 1)
    (step : ∀ u, (u+1)*C (u+1) = (4*u+2)*C u) (u : Nat) :
    (u+1)*C u*C u ≤ 16^u := by
  induction u with
  | zero => simp [base]
  | succ u ih =>
    apply Nat.le_of_mul_le_mul_left (c := (u+1)*(u+1)) _ (by exact Nat.mul_pos (by omega) (by omega))
    have e := step u
    have sq : ((u+1)*C (u+1))*((u+1)*C (u+1)) =
        ((4*u+2)*C u)*((4*u+2)*C u) := by rw [e]
    have a := Nat.mul_le_mul_left (u+2) (Nat.le_of_eq sq)
    have b : (u+2)*(4*u+2)*(4*u+2) ≤ 16*(u+1)*(u+1)*(u+1) := by grind
    have c := Nat.mul_le_mul_right (C u*C u) b
    have d := Nat.mul_le_mul_left (16*(u+1)*(u+1)) ih
    rw [Nat.pow_succ]
    grind

/-- The two end counts are complementary. Their difference covers
k layers, each bounded by the peak. The actual fibre rank increment
is sandwiched between them by submodularity. -/
theorem sandwich (low high total k peak wins : Nat)
    (sum : low + high = total) (window : high ≤ low + k*peak)
    (a : low ≤ wins) (b : wins ≤ high) :
    total ≤ 2*wins + k*peak ∧ 2*wins ≤ total + k*peak := by omega

/-- If k times the peak is at most 1/D of the fibre, the bias
above a fair guess is at most 1/(2D) before collision. -/
theorem scale (k u D total peak : Nat)
    (size : D*k*(D*k) ≤ u+1)
    (bound : (u+1)*peak*peak ≤ total*total) :
    D*(k*peak) ≤ total := by
  have := Nat.mul_le_mul_right (peak*peak) size
  by_cases h : total < D*(k*peak)
  · have := Nat.mul_le_mul h h
    grind
  · omega

open LinearMatroid.FieldReports

/-- Q groups, P points in a group. A pair has collision probability
(P-1)/(QP-1). -/
theorem pair (Q P : Nat) :
    Q*(P-1) ≤ Q*P-1 := by
  cases Q with
  | zero => simp
  | succ Q => rw [Nat.mul_sub]; omega

theorem reports {h m c a : Nat} (run : Run h 0 m c a)
    (s q e D : Nat)
    (risk : D*q ≤ 2*D*e + q + D*s*a) :
    h*D*q ≤ 2*h*D*e + h*q + 3*D*s*c := by
  have := Nat.mul_le_mul_left h risk
  have := Nat.mul_le_mul_left (D*s) (charge run)
  grind

end LinearMatroid.HiddenFibres
