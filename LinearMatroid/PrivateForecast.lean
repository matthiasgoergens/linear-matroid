import LinearMatroid.WindowCut

/-! Scheduling geometrically growing lists of private pivot searches. -/
namespace LinearMatroid.PrivateForecast

/-- One schedule entry buys this many rounds at this logarithmic width. -/
def price (s h : Nat) := 2^h * 2^(s-h)

theorem entry (s h : Nat) (le : h ≤ s) : price s h = 2^s := by
  unfold price
  rw [← Nat.pow_add, Nat.add_sub_of_le le]

def bill (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bill s k + price s k

theorem cost (s k : Nat) (le : k ≤ s+1) : bill s k = k * 2^s := by
  induction k with
  | zero => simp [bill]
  | succ k ih => rw [bill, ih (by omega), entry s k (by omega), Nat.succ_mul]

/-- A list index and a pivot count fitting the product budget get
enough rounds in the corresponding schedule entry. -/
theorem cover (s h i d : Nat) (width : i ≤ 2^(2^h))
    (fits : (d+1)*2^h ≤ 2^s) :
    ∃ j ≤ s, i ≤ 2^(2^j) ∧ d < 2^(s-j) := by
  have pos : 0 < (2:Nat)^h := Nat.pow_pos (by decide)
  have hs : h ≤ s := by
    apply Nat.le_of_not_gt
    intro bad
    have gt : (2:Nat)^s < 2^h := Nat.pow_lt_pow_right (by decide) bad
    rw [Nat.succ_mul] at fits
    omega
  refine ⟨h, hs, width, ?_⟩
  rw [← entry s h hs] at fits
  unfold price at fits
  rw [Nat.mul_comm (d+1)] at fits
  exact Nat.le_of_mul_le_mul_left fits pos

end LinearMatroid.PrivateForecast
