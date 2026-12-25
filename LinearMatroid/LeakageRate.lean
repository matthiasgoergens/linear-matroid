import LinearMatroid.GroupLeakage

/-! The varying-prefix bound and two-group obstruction in LEAKAGE_RATE.md. -/
namespace LinearMatroid.LeakageRate

/-- Probability of a fixed pattern of group mates at cutoff t. False
entries can also represent absent mates. -/
def mass (t : Rat) : List Bool → Rat
| [] => 1
| b::bs => (if b then t else 1-t) * mass t bs

theorem nn (s : Rat) (h : 0 ≤ s ∧ s ≤ 1) (bs : List Bool) : 0 ≤ mass s bs := by
  induction bs with
  | nil => simp [mass]; decide
  | cons b bs ih =>
    rw [mass]
    exact Rat.mul_nonneg (by split <;> grind) ih

/-- Cross-multiplied likelihood bound, including groups smaller than d.
The unused slots cost a factor one in the pattern probabilities. -/
theorem likelihood (s u : Rat) (time : 0 ≤ s ∧ s ≤ u ∧ u ≤ 1)
    (bs : List Bool) (k : Nat) (size : bs.length ≤ k) :
    (1-u)^k * mass s bs ≤ (1-s)^k * mass u bs := by
  induction k generalizing bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,mass]
  | succ k ih =>
    have mul (tail : List Bool) (len : tail.length ≤ k) (a b : Rat)
        (ha : 0 ≤ a) (h : (1-u)*a ≤ (1-s)*b) :
        (1-u)^(k+1) * (a * mass s tail) ≤ (1-s)^(k+1) * (b * mass u tail) := by
      have := Rat.mul_le_mul_of_nonneg_left (ih tail len)
        (Rat.mul_nonneg (show 0 ≤ 1-u by grind) ha)
      have := Rat.mul_le_mul_of_nonneg_right h
        (Rat.mul_nonneg (Rat.pow_nonneg (n := k) (show 0 ≤ 1-s by grind))
          (nn u (by grind) tail))
      rw [Rat.pow_succ,Rat.pow_succ]
      grind
    cases bs with
    | nil => simpa [mass] using mul [] (by simp) 1 1 (by decide) (by grind)
    | cons b tail =>
      simp only [List.length_cons] at size
      rw [mass,mass]
      apply mul tail (by omega)
      · split <;> grind
      · cases b <;> simp <;> grind

/-- Paying for resampling only on retention needs both the pivotal
event and the original priority below t. -/
theorem retain (t q joint paid : Rat)
    (independent : joint = t*q) (subset : paid ≤ joint) : paid ≤ t*q := by grind

/-- Normalised integrated bill. Scale the integrals by d(d-1).
z is the ratio of central binomial coefficient to 2d. -/
theorem upper (z K Q losses cov charge : Rat) (pos : 0 ≤ z)
    (lower : K ≤ z*charge) (sides : charge ≤ 2*losses + cov)
    (delay : losses ≤ Q) (resample : cov ≤ Q) :
    K ≤ 3*z*Q := by
  have := Rat.mul_le_mul_of_nonneg_left (show charge ≤ 3*Q by grind) pos
  grind

/-- Rank d with one parallel class and d unrestricted elements. -/
def quota (d a b : Nat) := min d (min 1 a + b)

theorem cut (d : Nat) (hd : 0 < d) :
    quota d d 0 + quota d 0 d = quota d d d + 1 := by unfold quota; omega

theorem pivotal (d a b : Nat) :
    quota d (a+1) b + quota d a (b+1) >
    quota d a b + quota d (a+1) (b+1) ↔ a = 0 ∧ b+1 = d := by
  unfold quota
  omega

theorem factorSix (z Q : Rat) (exampleMass : z*Q = 2) :
    3*z*Q = 6 := by grind

end LinearMatroid.LeakageRate
