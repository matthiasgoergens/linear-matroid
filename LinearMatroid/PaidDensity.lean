import LinearMatroid.CriticalDensity
import LinearMatroid.SampleCut

/-! Budget for exact calls inside a one-sided predictor. -/
namespace LinearMatroid.PaidDensity
open Classical SampleCut

-- Retain at most rank guesses. Any discarded excess is charged to errors.
theorem clip (k w f kept bad : Nat) (excess : w ≤ kept + f) (sub : bad ≤ f) :
    w + k*bad ≤ kept + (k+1)*f := by
  have := Nat.mul_le_mul_left k sub
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- Multiply all expectations by a common denominator. Q is the total
-- size of exact calls inside the prediction path, R the repair children.
theorem shrink (d n Q R e gain : Nat) (hd : 2 ≤ d)
    (path : d*Q + (d-1)*(16*d*e) + gain ≤ (d-1)*n)
    (square : d*R ≤ n + d*(8*d*e)) :
    d*(Q+R) + gain ≤ d*n := by
  have h := Nat.mul_le_mul_right (8*d*e) (show d ≤ 2*(d-1) by omega)
  rw [Nat.mul_add]
  have eq : 2*(d-1)*(8*d*e) = (d-1)*(16*d*e) := by grind
  rw [eq] at h
  rw [show (d-1)*n = d*n - n by rw [Nat.sub_mul, Nat.one_mul]] at path
  have := Nat.mul_le_mul_right n (show 1 ≤ d by omega)
  rw [Nat.one_mul] at this
  omega

-- The price a=d/(d-1) buys a sample rate 1/(2a).
-- Here s denotes the expected sample size and h the expected survivors.
theorem sample (d n s h k : Nat)
    (rate : 2*d*s = (d-1)*n) (survivors : (d-1)*h ≤ 2*d*k)
    (sparse : 4*d*k < (d-1)*n) :
    d*s + (d-1)*h < (d-1)*n := by
  rw [Nat.mul_assoc] at rate
  rw [show 4*d*k = 2*(2*d*k) by grind] at sparse
  omega

-- At the boundary a hard dual must have almost full sample rank.
theorem deficit (d n s h k mean slack : Nat)
    (rate : 2*d*s = (d-1)*n) (survivors : (d-1)*h = 2*d*mean)
    (hard : (d-1)*n ≤ d*s + (d-1)*h + slack)
    (boundary : 4*d*k ≤ (d-1)*n + slack) :
    4*d*(k-mean) ≤ 3*slack := by
  rw [Nat.mul_assoc] at rate
  rw [Nat.mul_sub, show 4*d*mean = 2*(2*d*mean) by grind]
  omega

-- A contraction chosen for an auxiliary answer can lose at most
-- the wrong labels in that answer. Calls are charged in both scores.
theorem transport (w f e bad k Q d : Nat) (err : bad ≤ f+e) :
    (d-1)*w + ((d-1)*(k*bad) + d*Q) ≤
      (d-1)*w + ((d-1)*(k*f) + d*Q) + (d-1)*(k*e) := by
  have h := Nat.mul_le_mul_left (d-1) (Nat.mul_le_mul_left k err)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega


-- Lower each inclusion probability using a monotone flag ignoring its own coin.
-- gap bounds k - p * E[old survivors], slack prices the new algorithm.
theorem tilt (p δ a count old new kept newKept gap slack : Rat)
    (pd : 0 ≤ p-δ) (pos : 0 ≤ δ)
    (budget : a*δ*count ≤ new-old+slack)
    (rank : p*(new-old) ≤ gap + δ*newKept)
    (mono : newKept ≤ kept+(new-old)) :
    (p-δ)*(a*δ*count) ≤ gap + δ*kept + (p-δ)*slack := by
  have := Rat.mul_nonneg pd (show 0 ≤ new-old+slack-a*δ*count by grind)
  have := Rat.mul_nonneg pos (show 0 ≤ kept+(new-old)-newKept by grind)
  grind

-- Flipping i on can only remove other retained labels when the
-- deletion flags are increasing. Its own retained status is irrelevant.
theorem feedback {α : Type} (M : Rank α) (S T : Mask α)
    (i : α) (tail : List α) (fresh : i ∉ tail)
    (shrinks : ∀ y, y ≠ i → T y → S y) :
    weak M S i tail → weak M T i tail := by
  intro h
  refine Rank.smaller ?_ h
  intro y hy
  have ne : y ≠ i := by intro e; subst y; exact fresh hy.1
  exact ⟨hy.1,shrinks y ne hy.2⟩

-- Conditional on every other coin, v and u are survival at i on
-- and off. r is the probability of retaining i if initially present.
theorem covariance (p r u v : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (keep : 0 ≤ r) (mono : u ≤ v) :
    p*r*((1-p)*u + p*v) ≤ p*r*v := by
  have := Rat.mul_nonneg (Rat.mul_nonneg lo keep)
    (Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ v-u by grind))
  grind

theorem balance (mass n high low : Rat) (decomp : mass = n/2+high-low)
    (bound : mass ≤ n/2) : high+low ≤ 2*low := by grind

end LinearMatroid.PaidDensity
