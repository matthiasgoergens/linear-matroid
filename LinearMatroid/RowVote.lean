import Std

/-! First-error charging for five independent adaptive row passes. -/
namespace LinearMatroid.RowVote

private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have lo : 0 ≤ -x := by grind
    have := Rat.mul_nonneg lo lo
    grind

/-- A distinguished member of a triple pays only if both other
passes have not visited the key before this step. -/
theorem factor (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
    p + (1+p)*((1-p)*(1-p)) ≤ 1 := by
  have h := Rat.mul_nonneg (Rat.mul_nonneg lo lo) (show 0 ≤ 1-p by grind)
  grind

/-- Finite time horizon. s bounds expected previous errors plus the
intrinsic error parameter. u is the probability of nonarrival. -/
inductive Charges (p : Rat) : Rat → Rat → Rat → Prop
  | stop (s u : Rat) : Charges p s u 0
  | step {s u fresh next bill : Rat}
      (nonneg : 0 ≤ next)
      (cost : fresh ≤ p*s) (growth : next ≤ (1+p)*s)
      (tail : Charges p next ((1-p)*u) bill) :
      Charges p s u (fresh*u*u+bill)

theorem triple {p s u bill : Rat} (lo : 0 ≤ p) (hi : p ≤ 1)
    (run : Charges p s u bill) (hs : 0 ≤ s) : bill ≤ s*u*u := by
  induction run with
  | stop a b =>
    have h := Rat.mul_nonneg hs (sq_nonneg b)
    grind
  | @step a b fresh next rest nonneg cost growth tail ih =>
    have bound := ih nonneg
    have c := Rat.mul_le_mul_of_nonneg_right cost (sq_nonneg b)
    have g := Rat.mul_le_mul_of_nonneg_right growth (sq_nonneg ((1-p)*b))
    have f := Rat.mul_le_mul_of_nonneg_right (factor p lo hi)
      (Rat.mul_nonneg hs (sq_nonneg b))
    grind

theorem five (k charge wrong : Rat) (tripleBound : charge ≤ 3*k)
    (unionBound : wrong ≤ 10*charge) : wrong ≤ 30*k := by grind

end LinearMatroid.RowVote
