import Std

/-! A weighted first-error bound when a draw can touch multiple
labels of the same region. No common order across rows is assumed. -/
namespace LinearMatroid.RegionVotes

/-- A cap on per-label voting probability controls the expected mass
committed in error. The sampling rate is p and exposure is a. -/
theorem charge (a p k old fresh errors : Rat)
    (ha : 0 ≤ a) (e : errors ≤ p*(k+old))
    (cost : fresh ≤ a*errors) : fresh ≤ 2*(p*a/2)*(k+old) := by
  have := Rat.mul_le_mul_of_nonneg_left e ha
  grind

theorem factor (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) :
    x + (1+2*x)*((1-x)*(1-x)*(1-x)) ≤ 1 := by
  have sq := Rat.mul_nonneg lo lo
  have z := Rat.mul_nonneg (show 0 ≤ 1-x by grind)
    (Rat.mul_nonneg sq (show 0 ≤ 3-2*x by grind))
  grind

/-- u is the probability that three other passes are all still waiting. -/
inductive Bill (x : Rat) : Rat → Rat → Rat → Prop
  | stop (s u : Rat) : Bill x s u 0
  | step {s u fresh next rest : Rat}
      (nonneg : 0 ≤ next)
      (cost : fresh ≤ 2*x*s) (growth : next ≤ (1+2*x)*s)
      (tail : Bill x next (u*((1-x)*(1-x)*(1-x))) rest) :
      Bill x s u (fresh*u+rest)

theorem earliest {x s u b : Rat} (lo : 0 ≤ x) (hi : x ≤ 1)
    (run : Bill x s u b) (hs : 0 ≤ s) (hu : 0 ≤ u) : b ≤ 2*s*u := by
  induction run with
  | stop a w =>
    have := Rat.mul_nonneg hs hu
    grind
  | @step a w fresh next rest nn cost growth tail ih =>
    have l : 0 ≤ 1-x := by grind
    have h := Rat.mul_nonneg hu (Rat.mul_nonneg (Rat.mul_nonneg l l) l)
    have it := ih nn h
    have f := Rat.mul_le_mul_of_nonneg_right cost hu
    have g := Rat.mul_le_mul_of_nonneg_right growth h
    have z := Rat.mul_le_mul_of_nonneg_right (factor x lo hi) (Rat.mul_nonneg hs hu)
    grind

theorem majority (K single four wrong : Rat)
    (a : single ≤ 2*K) (b : four ≤ 4*single) (c : wrong ≤ 35*four) :
    wrong ≤ 280*K := by grind

/-- At an interior slot the true winners are the left half of this
position's early packet and the right half of the previous early packet. -/
theorem interior (i : Nat) :
    10*(i+1) < 10*i+11 ∧ 10*i+11 < 10*i+12 ∧ 10*i+12 < 10*(i+1)+9 := by
  omega

/-- Even the later packet at i is componentwise earlier than the
early packet at i+1. Any common strictly order-preserving score
therefore puts both packets of i first. -/
theorem sweeps (i : Nat) (f : Nat → Nat → Nat)
    (mono : ∀ a b c d, a < c → b < d → f a b < f c d) :
    f (10*i) (10*i+11) < f (10*i+9) (10*i+12) ∧
    f (10*i+9) (10*i+12) < f (10*(i+1)) (10*(i+1)+11) := by
  constructor <;> apply mono <;> omega

end LinearMatroid.RegionVotes
