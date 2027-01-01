import Std

/-! Retiring whole keys in irregular batches. The target is fixed
throughout, even though row decisions change after each step. -/
namespace LinearMatroid.RetireVotes

/-- Removed keys have masses a,b according as the predicted endpoint
agrees or disagrees with the target. Their pre-step distances from
the target are x,y. A bad wrong commitment is one with less than
three quarters contrary votes. -/
theorem potential (rest x y b w next bad : Nat)
    (bound : y ≤ b)
    (spill : next ≤ rest+x+(b-y))
    (strong : 3*b ≤ 4*y + 3*bad) :
    2*next + (w+b) ≤ 2*(rest+x+y)+w + 3*bad := by omega

/-- Add one wrong key to the strong-commitment inequality. -/
theorem classify (d r : Nat) :
    3*d ≤ 4*r + 3*(if 4*r < 3*d then d else 0) := by
  split <;> omega

/-- A bad unanimous wrong event needs a sampled contrary vote and
no agreeing vote. h bounds the latter probability. -/
theorem charge (d r p h prob eps : Rat)
    (hd : 0 ≤ d) (hr : 0 ≤ r)
    (event : prob ≤ p*r*h)
    (small : 3*(p*d)*h ≤ eps) : 3*d*prob ≤ eps*r := by
  have := Rat.mul_le_mul_of_nonneg_left event (show 0 ≤ 3*d by grind)
  have := Rat.mul_le_mul_of_nonneg_right small hr
  grind

/-- Exponential tail slack using only e ≥ 2 at λ = 64(t+1). -/
theorem tail (t : Nat) :
    192*(t+1)*2^(t+2) ≤ 2^(16*(t+1)) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 16*(t+1+1) = 16*(t+1)+16 by omega, Nat.pow_add 2 (16*(t+1)) 16,
        show t+1+2 = t+2+1 by omega, Nat.pow_succ]
    have step := Nat.mul_le_mul_right (2^(t+2))
      (show 192*(t+1+1) ≤ 2*(192*(t+1)) by omega)
    grind

/-- At most half a unit of cumulative growth. -/
inductive History (k : Rat) : Rat → Rat → Prop
  | init : History k 0 (2*k)
  | step {s q eps next : Rat} (past : History k s q)
      (pos : 0 ≤ eps) (budget : s+eps ≤ 1/2)
      (grow : next ≤ q + eps*q) : History k (s+eps) next

theorem stable {s q k : Rat} (pos : 0 ≤ k) (run : History k s q) :
    q ≤ 2*k + 4*k*s ∧ q ≤ 4*k := by
  induction run with
  | init => grind
  | @step s q eps next past he hb hg ih =>
    have := Rat.mul_le_mul_of_nonneg_left ih.2 he
    have := Rat.mul_le_mul_of_nonneg_left hb pos
    grind

/-- Forecast using the current bits for the final live keys. -/
theorem endgame (k p w error : Rat) (hp : 0 ≤ p)
    (stable : 2*p+w ≤ 4*k) (triangle : error ≤ k+p+w) :
    error ≤ 5*k := by grind

end LinearMatroid.RetireVotes
