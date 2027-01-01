import Std

/-! The top bit modulo 2^(k+1) and the odd multipliers in its spectrum. -/
namespace LinearMatroid.CarryBit

def high (h s : Nat) : Bool := decide (h ≤ s % (2*h))

theorem flip (h s : Nat) (hp : 0 < h) :
    high h (s+h) = !(high h s) := by
  have lt := Nat.mod_lt s (show 0 < 2*h by omega)
  unfold high
  rw [← Nat.mod_add_mod]
  by_cases a : s % (2*h) < h
  · rw [Nat.mod_eq_of_lt (show s % (2*h) + h < 2*h by omega)]
    simp [Nat.not_le_of_lt a]
  · rw [Nat.mod_eq_sub_mod (show 2*h ≤ s % (2*h) + h by omega),
        Nat.mod_eq_of_lt (show s % (2*h) + h - 2*h < 2*h by omega)]
    simp [Nat.le_of_not_lt a,show ¬ h ≤ s % (2*h) + h - 2*h by omega]

theorem shift (j h s : Nat) :
    ((2*j+1)*(s+h)) % (2*h) = ((2*j+1)*s+h) % (2*h) := by
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨0,j,by simp [Nat.mul_add,Nat.add_mul]; grind⟩

theorem injective (j k x y : Nat) (hx : x < 2^k) (hy : y < 2^k)
    (eq : ((2*j+1)*x) % (2^k) = ((2*j+1)*y) % (2^k)) : x = y := by
  induction k generalizing x y with
  | zero => simp at hx hy; omega
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2] at hx hy eq
    let h := 2^k
    have hp : 0 < h := Nat.pow_pos (by decide)
    have small := congrArg (fun n => n % h) eq
    change ((2*j+1)*x) % (2*h) % h = ((2*j+1)*y) % (2*h) % h at small
    rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_mod] at small
    have same : x % h = y % h := by
      apply ih _ _ (Nat.mod_lt x hp) (Nat.mod_lt y hp)
      simpa only [h,Nat.mul_mod_mod] using small
    have step (z : Nat) (l : z < 2*h) : z = z%h ∨ z = z%h+h := by
      by_cases a : z < h
      · exact .inl (Nat.mod_eq_of_lt a).symm
      · right
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt a),Nat.mod_eq_of_lt (show z-h < h by omega)]
        omega
    have diff (a : Nat) : ((2*j+1)*(a+h)) % (2*h) ≠ ((2*j+1)*a) % (2*h) := by
      rw [shift]
      intro e
      have f := flip h ((2*j+1)*a) hp
      unfold high at f
      rw [e] at f
      simp at f
    change x < 2*h at hx
    change y < 2*h at hy
    change ((2*j+1)*x) % (2*h) = ((2*j+1)*y) % (2*h) at eq
    have dx := diff x
    have dy := diff y
    rcases step x hx with a|a <;> rcases step y hy with b|b
    · omega
    · rw [show y = x+h by omega] at eq; exact (dx eq.symm).elim
    · rw [show x = y+h by omega] at eq; exact (dy eq).elim
    · omega

end LinearMatroid.CarryBit
