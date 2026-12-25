import Std

namespace LinearMatroid.CutBarrier

/-- A cube edge has endpoints in opposite halves of one dyadic
block. A cut anywhere between them singles out a direction. -/
theorem charge (base width x c y : Nat)
    (a : base ≤ x) (b : x < base+width)
    (d : base+width ≤ y) (e : y < base+2*width)
    (l : x ≤ c) (r : c ≤ y) :
    (base ≤ x ∧ x < base+width ∧ base+width ≤ c ∧ c < base+2*width) ∨
    (base ≤ c ∧ c < base+width ∧ base+width ≤ y ∧ y < base+2*width) := by
  omega

/-- Opposite halves of an aligned dyadic interval identify its
scale uniquely. Here u and v are the ordered location numbers. -/
theorem uniqueScale (u v i j a b : Nat)
    (hi : u / 2^i = 2*a) (ki : v / 2^i = 2*a+1)
    (hj : u / 2^j = 2*b) (kj : v / 2^j = 2*b+1) : i = j := by
  have one : ∀ x y p q t : Nat, x / 2^p = 2*t → y / 2^p = 2*t+1 →
      p < q → x / 2^q = y / 2^q := by
    intro x y p q t hx hy h
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr, Nat.pow_add, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        hx, hy]
    have eq : (2*t)/2 = (2*t+1)/2 := by omega
    rw [eq]
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := one u v i j a hi ki h
    omega
  · exact h
  · have := one u v j i b hj kj h
    omega

/-- If the charged home and satellite remain together after the
first touch, the destination must be on the cut boundary. -/
theorem boundary (x y c : Nat) (diff : x ≠ c)
    (between : (x ≤ c ∧ c ≤ y) ∨ (y ≤ c ∧ c ≤ x))
    (together : (x ≤ c ∧ y ≤ c) ∨ (c ≤ x ∧ c ≤ y)) : y = c := by omega

/-- Descending further without losing a point at an extremal
location cannot displace that location from the boundary. -/
theorem persists (lo hi a b y : Nat) (inside : lo ≤ a ∧ b ≤ hi)
    (contains : a ≤ y ∧ y ≤ b) (edge : y = lo ∨ y = hi) :
    y = a ∨ y = b := by omega

end LinearMatroid.CutBarrier

namespace LinearMatroid.CutBarrier

/-- A protected home contains m resident losers and 2m core
resident winners. Fewer than m removals leave a large component
and both kinds represented. -/
theorem core (m w l : Nat) (few : w+l < m) :
    0 < m-l ∧ m < 2*m-w ∧ 2*m < (2*m-w)+(m-l) := by omega

/-- One charged satellite can be lost per removed satellite, and
all m satellites of a damaged home are paid by m removed residents. -/
theorem retained (N m damaged res sat lost kept : Nat)
    (paid : damaged*m ≤ res) (missing : lost ≤ damaged*m+sat)
    (half : 2*(lost+kept) = N) :
    N ≤ 2*kept + 2*(res+sat) := by omega

end LinearMatroid.CutBarrier
