import LinearMatroid.Cover

/-! A monotone interpolation of independent bits. Switches are traced
one at a time. The coin calculation uses a common denominator. -/
namespace LinearMatroid.PilotTilt
variable {α : Type}

def finish (S : Mask α) : List α → Mask α
  | [] => S
  | i :: is => finish (add i S) is

def response (R : α → Mask α → Nat) (S : Mask α) : List α → Nat
  | [] => 0
  | i :: is => (R i (add i S) - R i S) + response R (add i S) is

/-- Along the coupled path only the switching coordinate's own
response is charged. A jump can change many other coordinates. -/
theorem path (R : α → Mask α → Nat) (J : Mask α → Nat) (s : Nat)
    (cap : ∀ i X, R i X ≤ s)
    (mono : ∀ i X, J X ≤ J (add i X))
    (detect : ∀ i X, R i X < R i (add i X) → J X < J (add i X))
    (xs : List α) (S : Mask α) :
    response R S xs + s * J S ≤ s * J (finish S xs) := by
  induction xs generalizing S with
  | nil => simp [response,finish]
  | cons i is ih =>
    have h := ih (add i S)
    have a : R i (add i S) - R i S + s * J S ≤ s * J (add i S) := by
      by_cases e : R i S < R i (add i S)
      · have z := Nat.mul_le_mul_left s (show J S + 1 ≤ J (add i S) from detect i S e)
        rw [Nat.mul_add,Nat.mul_one] at z
        have := cap i (add i S)
        omega
      · have := Nat.mul_le_mul_left s (mono i S)
        omega
    rw [response,finish]
    omega

/-- At upper probability b/d, centre the coin at the original a/d.
The first term is drift, the second is the conditional response. -/
theorem recenter (a b d low high : Int) :
    b*(d-a)*high - (d-b)*a*low =
      (b-a)*(b*high+(d-b)*low) + b*(d-b)*(high-low) := by
  grind

/-- Bound the numerator when both tilted Bernoulli variances
are controlled by v/d. Here w/d bounds the tilt. -/
theorem coin (a b d low high s w v : Nat)
    (ab : a ≤ b) (bd : b ≤ d) (tilt : b-a ≤ w)
    (order : low ≤ high) (cap : high ≤ s) (variance : b*(d-b) ≤ v*d) :
    b*(d-a)*high ≤ (d-b)*a*low + w*(d*s) + v*d*(high-low) := by
  have m : b*high+(d-b)*low ≤ d*s := by
    have z := Nat.add_le_add (Nat.mul_le_mul_left b cap)
      (Nat.mul_le_mul_left (d-b) (Nat.le_trans order cap))
    rwa [← Nat.add_mul, Nat.add_sub_of_le bd] at z
  have l := Nat.mul_le_mul tilt m
  have r := Nat.mul_le_mul_right (high-low) variance
  have eq : b*(d-a)*high = (d-b)*a*low +
      (b-a)*(b*high+(d-b)*low) + b*(d-b)*(high-low) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub bd,Int.ofNat_sub ab,
      Int.ofNat_sub order,Int.ofNat_sub (Nat.le_trans ab bd)]
    have h := recenter a b d low high
    omega
  omega

end LinearMatroid.PilotTilt
