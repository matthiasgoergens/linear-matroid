import Std

/-! Uniform forecasts on a released fragment. Counts are in copies. -/
namespace LinearMatroid.UniformRelease

def fill (q total before : Nat) := min q (total - q * before)

/-- When releasing a new label, equality to its interior reservation
means that it is inserted at exactly one gap in the sample. -/
theorem gap (q p m i : Nat) (lo : 0 < p) (hi : p < q) :
    fill q (p*(m+1)) i = p ↔ q*i = p*m := by
  unfold fill
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- A vote for the added label has a definite direction on either
side of the sample quota. -/
theorem vote (q p m i : Nat) (lo : 0 < p) (hi : p < q) :
    (fill q (p*(m+1)) i > p ↔ q*i < p*m) ∧
    (fill q (p*(m+1)) i < p ↔ q*i > p*m) := by
  unfold fill
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Frozen labels use exactly their quota, leaving the same density
on the released fragment. -/
theorem residue (q a p g s : Nat) (eq : q*a = p*g) (le : s ≤ g) :
    q*a - p*(g-s) = p*s := by
  rw [Nat.mul_sub,eq]
  have := Nat.mul_le_mul_left p le
  omega

/-- The bundled uniform rank is strictly above the interior forecast
on every proper nonempty subset of a fragment. -/
theorem strict (q p m i : Nat) (lo : 0 < p) (hi : p < q)
    (ne : 0 < i) (pr : i < m) :
    p*i < min (q*i) (p*m) := by
  have := Nat.mul_lt_mul_of_pos_right hi ne
  have := Nat.mul_lt_mul_of_pos_left pr lo
  omega

/-- In the released clone list the uniform answer is a prefix of size
a. An approximate witness misses at most e of those positions.
Greedy wins at least as many positions in the prefix and has the
same total as the witness. -/
theorem prefixError (a total witnessInside greedyInside e : Nat)
    (feas : witnessInside ≤ total) (cap : witnessInside ≤ a)
    (greedyCap : greedyInside ≤ a) (within : greedyInside ≤ total)
    (err : a-witnessInside + (total-witnessInside) ≤ e)
    (dominance : witnessInside ≤ greedyInside) :
    a-greedyInside + (total-greedyInside) ≤ e := by omega

end LinearMatroid.UniformRelease
