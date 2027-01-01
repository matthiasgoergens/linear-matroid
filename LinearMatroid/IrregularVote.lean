import Std

/-! Voting under unequal exposure rates. -/
namespace LinearMatroid.IrregularVote

/-- One large fragment either gets paid for or splits in two.
A miss probability at most 1/4 supports two credits. -/
theorem fragment (miss : Rat) (h : 4*miss ≤ 1) :
    (1-miss)+2*miss*2 ≤ 2 := by grind

/-- Conditional one-draw account for intrinsic disagreements k
and accumulated mass w of votes contrary to the target. -/
theorem growth (k w w' p : Rat) (h : w' ≤ w+p*(k+w)) :
    k+w' ≤ (1+p)*(k+w) := by grind

/-- Spill when forcing a whole previous sample's key predictions. -/
theorem initial (minority old shifted w : Nat)
    (charge : shifted ≤ minority + old)
    (new : w ≤ minority + shifted) :
    old + w ≤ 2*(minority+old) := by omega

/-- Moving from exponent s=t+j to t leaves exponential slack. -/
theorem slack (t j : Nat) (step : 16*j ≤ t ∨ j = 1) :
    2*(6*j) + t ≤ 2*t + 12 := by omega

/-- Uniform source clock, two opportunities for a blocker, sufficient
probability for even one, and an untouched tail. -/
theorem promotion (J j width early unseen past : Rat)
    (a : 1 ≤ 4*J*width) (b : 1 ≤ 16*early)
    (c : 1 ≤ 4*j*unseen) (d : 1 ≤ 2*past) :
    1 ≤ 512*J*j*(width*early*unseen*past) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 16*early by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*j*unseen by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 4*j*unseen by grind)
  have h4 : 1 ≤ 4*J*width*(16*early)*(4*j*unseen) := by grind
  have h5 := Rat.mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2*past by grind)
  grind

/-- A constant marginal bias survives majority even without
independence across repetitions. -/
theorem majority (fail : Rat) (wrong : Rat)
    (bias : 2 ≤ 3*fail) (split : fail ≤ wrong + (1-wrong)/2) :
    1 ≤ 3*wrong := by grind

/-- With P slopes and P by P^2 points, two distinct points cannot
meet in two groups. Here d is the absolute slope difference and
x is the absolute horizontal displacement. -/
theorem lines (P d x : Nat) (pos : 0 < d) (small : d < P)
    (hx : x < P) (cong : P*P ∣ d*x) : x = 0 := by
  by_cases h : x = 0
  · exact h
  have lt := Nat.mul_lt_mul_of_lt_of_lt small hx
  have ge := Nat.le_of_dvd (Nat.mul_pos pos (show 0 < x by omega)) cong
  omega

end LinearMatroid.IrregularVote
