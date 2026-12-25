import LinearMatroid.AnchorInformation

namespace LinearMatroid.ReadKeys

/-- Encode all requested scales of one destination, in descending order. -/
theorem reports (xs : List Nat) (top : Nat)
    (h : xs.Pairwise (fun x y => 2*y ≤ x))
    (e : ∀ x ∈ xs, 2*x ≤ top) :
    2*(top + xs.sum) ≤ 4*top := by
  have := AnchorInformation.last xs h top e
  omega

/-- Surprisal minus extra length, either keeping one incoming arrow
or sending all destination groups. -/
theorem popular (k r v info extra : Nat) (hk : 1 ≤ k)
    (cases : (v ≤ 64*k*r ∧ r ≤ 8*k*info ∧ extra = 0) ∨
      (64*k*r ≤ v ∧ v ≤ 4*k*info ∧ extra ≤ 4*r)) :
    v + 512*k*k*extra ≤ 512*k*k*info := by
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have := Nat.mul_le_mul_left (64*k) b
    subst extra
    grind
  · have e := Nat.mul_le_mul_left (4*k) c
    have d : v + 8*k*extra ≤ 8*k*info := by grind
    have f := Nat.mul_le_mul_left (64*k) d
    have := Nat.mul_le_mul_right v (show 1 ≤ 64*k by omega)
    grind

theorem absorb (K base bad good work div : Nat)
    (budget : work ≤ base + 2*(good+bad))
    (code : 4*good ≤ 16384*K*(div+base) + work) :
    good ≤ 8192*K*(div+base) + base + bad := by
  rw [show 16384*K*(div+base) = 2*(8192*K*(div+base)) by grind] at code
  omega

/-- A satellite crossing its home boundary decides the winner. -/
theorem movement (p w : Rat) (hp : 0 ≤ p) (low : 7/16 ≤ w) (high : w ≤ 9/16)
    (bit : Rat) (h : bit = 0 ∨ bit = 1) :
    p/8 ≤ p*(bit-w)*(bit-w) := by
  have b : 1/8 ≤ (bit-w)*(bit-w) := by
    have a := Rat.mul_nonneg (show 0 ≤ w-7/16 by grind) (show 0 ≤ w+7/16 by grind)
    have c := Rat.mul_nonneg (show 0 ≤ 9/16-w by grind) (show 0 ≤ 1-w+7/16 by grind)
    rcases h with rfl | rfl <;> grind
  have := Rat.mul_nonneg hp (show 0 ≤ (bit-w)*(bit-w)-1/8 by grind)
  grind

theorem shared (t u : Int) : 2*t*u ≤ t*(t-1) + t + u*u := by
  have s : 0 ≤ (t-u)*(t-u) := by
    by_cases h : t ≤ u
    · have := Int.mul_nonneg (show 0 ≤ u-t by omega) (show 0 ≤ u-t by omega)
      grind
    exact Int.mul_nonneg (by omega) (by omega)
  grind

end LinearMatroid.ReadKeys
