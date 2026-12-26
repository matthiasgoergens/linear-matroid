import LinearMatroid.PaidDensity
import LinearMatroid.MaskReplay
import LinearMatroid.PartialStep

/-! Balanced proxy, replay budget, and paired changes of sampling rate. -/
namespace LinearMatroid.TiltPair
open Classical
noncomputable section

/-- On each of the two parts H marks the correct local side of the
answer and F is its half-rank truncation. Predict all of H's positions
positively or run a predictor W for F, each with probability one half. -/
theorem proxy {α : Type} (xs : List α) (H F W : α → Prop)
    (sub : ∀ x, F x → H x) :
    tally (fun x _ => H x) xs + tally (fun x _ => W x ↔ H x) xs ≥
    tally (fun x _ => F x) xs + tally (fun x _ => W x ↔ F x) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := sub x
    simp only [tally]
    grind

end

/-- Block j is allowed to select its own adaptive experiment using
all previous training observations. A gain exceeding slack cannot
persist indefinitely. -/
theorem telescope (r g : Nat → Rat) (slack : Rat) (k : Nat)
    (step : ∀ i < k, r (i+1) + g i ≤ r i + slack) :
    r k + ((List.range k).map g).sum ≤ r 0 + (k : Rat)*slack := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => step i (by omega))
    have next := step k (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    simp
    grind

/-- Local price of using the less informed decision, for either sign. -/
theorem regret (q r sign : Rat) (lo : -1 ≤ sign) (hi : sign ≤ 1)
    (loss : Rat) (best : sign*(r-1/2) ≤ loss) (t : Rat) (pos : 0 < t) :
    2*t*(sign*(q-1/2)-loss) ≤ t*t + (q-r)*(q-r) := by
  have a := Rat.mul_nonneg (show 0 ≤ t*t by
    exact Rat.mul_nonneg (by grind) (by grind))
    (Rat.mul_nonneg (show 0 ≤ 1-sign by grind) (show 0 ≤ 1+sign by grind))
  have b := Rat.mul_nonneg (show 0 ≤ 2*t by grind) (show 0 ≤ loss-sign*(r-1/2) by grind)
  have c : 0 ≤ (q-r-t*sign)*(q-r-t*sign) := by
    by_cases h : 0 ≤ q-r-t*sign
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(q-r-t*sign) := by grind
      have := Rat.mul_nonneg h' h'
      grind
  grind

/-- When a flag adds a missing label at conditional rate r,
its original coin and final survival are positively correlated. -/
theorem addition (p r u v : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (rate : r ≤ 1) (mono : u ≤ v) :
    (p+(1-p)*r)*((1-p)*u+p*v) ≤ p*v+(1-p)*r*u := by
  have := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0 ≤ 1-p by grind))
    (Rat.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ v-u by grind))
  grind

-- In this identity z is the original expected survivor count.
-- L counts old survivors in the low group, and z-L in the high group.
theorem pair (n m z L down up k p a δ : Rat)
    (price : a*p = 1/2)
    (lower : (p-δ)*down+δ*(z-L) ≤ k)
    (upper : (p+δ)*up-δ*L ≤ k) :
    p*n + δ*((m/2-L) + ((z-L)-(n-m)/2)) - a*δ*δ*n ≤
      2*k + (p-δ)*(n/2 + a*δ*m - down) +
            (p+δ)*(n/2 - a*δ*(n-m) - up) := by
  have h := congrArg (fun x => x*δ*(2*m-n)) price
  grind

theorem optimum (a δ b : Rat) (chosen : 2*a*δ = b) :
    4*a*(δ*b-a*δ*δ) = b*b := by
  rw [← chosen]
  grind

theorem endpoint (p a b g : Rat) (price : 2*a*p = 1)
    (adv : b*b ≤ 8*a*g) (pos : 0 < p) :
    p*b*b ≤ 4*g := by
  have := Rat.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ 8*a*g-b*b by grind)
  have := congrArg (fun x => 4*x*g) price
  grind

end LinearMatroid.TiltPair
