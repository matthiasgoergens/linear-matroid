import Std

/-! Sampling whole matroids. For a fixed key only rows where it wins
affect its count. Each such row contributes s with probability p=1/s. -/
namespace LinearMatroid.RowSketch

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

def second (p s : Rat) : Nat → Rat → Rat
  | 0, z => z*z
  | m+1, z => (1-p)*second p s m (z-1) + p*second p s m (z+s-1)

theorem variance (p s : Rat) (inv : p*s = 1) (m : Nat) (z : Rat) :
    second p s m z = z*z + (m : Rat)*(s-1) := by
  induction m generalizing z with
  | zero => simp [second]; grind
  | succ m ih =>
    rw [second, ih, ih]
    push_cast
    grind

def deviation (p s : Rat) : Nat → Rat → Rat
  | 0, z => if z < 0 then -z else z
  | m+1, z => (1-p)*deviation p s m (z-1) + p*deviation p s m (z+s-1)

theorem young (p s : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (m : Nat) (z : Rat) :
    2*s^3*deviation p s m z ≤ second p s m z + s^6 := by
  induction m generalizing z with
  | zero =>
    simp only [second,deviation]
    split
    · have := sq (z+s^3)
      grind
    · have := sq (z-s^3)
      grind
  | succ m ih =>
    have a := Rat.mul_le_mul_of_nonneg_left (ih (z-1)) (show 0 ≤ 1-p by grind)
    have b := Rat.mul_le_mul_of_nonneg_left (ih (z+s-1)) lo
    rw [second,deviation]
    grind

theorem key (p s : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (inv : p*s = 1) (m : Nat) :
    2*s^2*deviation p s m 0 ≤ (m : Rat) + s^5 := by
  have a := young p s lo hi m 0
  rw [variance p s inv] at a
  have b := Rat.mul_le_mul_of_nonneg_left a lo
  have d : p*s^6 = s^5 := by grind
  have e : p*(2*s^3*deviation p s m 0) = 2*s^2*deviation p s m 0 := by grind
  have f : p*(m*s) = m := by grind
  have c := Rat.mul_nonneg lo (show (0 : Rat) ≤ m by grind)
  grind

theorem bill (p s V u k paid : Rat) (inv : p*s = 1)
    (err : 2*s^2*k ≤ V + s^5*u)
    (cost : paid ≤ p*V + (2*p*V + 2*s*k)) (pos : 0 ≤ s) :
    s*paid ≤ 4*V + s^5*u := by
  have h : s*(p*V) = V := by grind
  have := Rat.mul_le_mul_of_nonneg_left cost pos
  grind

end LinearMatroid.RowSketch
