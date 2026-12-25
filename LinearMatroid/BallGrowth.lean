import Std

namespace LinearMatroid.BallGrowth

/-- Iterate a rational growth exponent a/b with all powers cleared. -/
theorem iterate (n a b r : Nat) (f : Nat → Nat) (ab : a ≤ b)
    (seed : 1 ≤ f 0)
    (step : ∀ i < r, n^(b-a) * (f i)^a ≤ (f (i+1))^b) :
    n^(b^r-a^r) ≤ (f r)^(b^r) := by
  induction r with
  | zero => simpa using seed
  | succ r ih =>
    have prev := ih (fun i hi => step i (by omega))
    have sub : a^r ≤ b^r := Nat.pow_le_pow_left ab _
    have exp : b^(r+1) - a^(r+1) = (b-a)*b^r + (b^r-a^r)*a := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib,
        Nat.mul_comm b (b^r), Nat.mul_comm a (b^r)]
      have := Nat.mul_le_mul_left (b^r) ab
      have := Nat.mul_le_mul_right a sub
      omega
    calc
      n^(b^(r+1)-a^(r+1)) = (n^(b-a))^(b^r) * (n^(b^r-a^r))^a := by
        rw [exp, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
      _ ≤ (n^(b-a))^(b^r) * ((f r)^(b^r))^a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prev _)
      _ = (n^(b-a) * (f r)^a)^(b^r) := by
        rw [Nat.mul_pow, ← Nat.pow_mul (f r), Nat.mul_comm (b^r), Nat.pow_mul]
      _ ≤ ((f (r+1))^b)^(b^r) := Nat.pow_le_pow_left (step r (by omega)) _
      _ = (f (r+1))^(b^(r+1)) := by rw [Nat.pow_succ b, Nat.mul_comm (b^r), Nat.pow_mul]

/-- A radius sufficient to cover more than three quarters of all vertices. -/
theorem large (n a b r : Nat) (f : Nat → Nat) (hn : 0 < n)
    (ha : 1 ≤ a) (ab : a ≤ b) (seed : 1 ≤ f 0)
    (step : ∀ i < r, n^(b-a) * (f i)^a ≤ (f (i+1))^b)
    (radius : 3^(b^r) * n^(a^r) < 4^(b^r)) :
    3*n < 4*f r := by
  have hb : 0 < b := by omega
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt (Nat.pow_pos hb)) (n := b^r)).mp
  calc
    (3*n)^(b^r) = 3^(b^r) * n^(a^r) * n^(b^r-a^r) := by
      rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add,
        Nat.add_sub_of_le (Nat.pow_le_pow_left ab r)]
    _ < 4^(b^r) * n^(b^r-a^r) :=
      Nat.mul_lt_mul_of_pos_right radius (Nat.pow_pos hn)
    _ ≤ 4^(b^r) * (f r)^(b^r) := Nat.mul_le_mul_left _ (iterate n a b r f ab seed step)
    _ = (4*f r)^(b^r) := (Nat.mul_pow 4 (f r) _).symm

end LinearMatroid.BallGrowth
