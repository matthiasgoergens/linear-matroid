import LinearMatroid.SplitTotal

namespace LinearMatroid.Runnable
open TerminalPartition SampleMass

variable {r : List Nat → Nat} {w : Nat → Nat} {lt : Nat → Nat → Bool} {E : List Nat}

/-- Independent anchor selection with probability 1/(q+1). The
normalising denominator (q+1)^n is kept on the right throughout. -/
theorem split_expected_at (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ x y, w x = w y → x = y) (nd : E.Nodup)
    {j q : Nat} (prob : 2^j = q+1) (big : E.length < 2^(2^j)) :
    mass q (fun s => (splitProg r E s).cost lt) E ≤
      (q+1)^E.length * ((108 + 16*j)*E.length + 12) := by
  have bound := SampleMass.mono q
    (fun s => 2^j * (splitProg r E s).cost lt)
    (fun s => 2^j * (2^j*s.length + overhead j E.length) + collisions w s E) E
    (fun _ sub => split_cost law ord inj nd sub big)
  rw [SampleMass.scale, SampleMass.add, SampleMass.scale, SampleMass.add,
    SampleMass.scale, SampleMass.const, prob, SampleMass.length] at bound
  have coll := expected_collisions q nd inj
  have lim : mass q (fun s => collisions w s E) E ≤
      (q+1) * ((q+1)^E.length * (2*E.length)) := by
    apply Nat.le_trans coll
    rw [Nat.mul_left_comm (q+1), ← Nat.mul_assoc (q+1) 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
  apply Nat.le_trans bound
  apply Nat.le_trans (Nat.add_le_add_left lim _)
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold overhead
  simp only [Nat.add_mul]
  omega

def sampleDepth (n : Nat) := heightOf (heightOf n)
def skipCount (n : Nat) := 2^(sampleDepth n) - 1

/-- Expected comparison count of the full split program on each
fixed order. This excludes the separate certifiedLog wrapper. -/
theorem split_expected (law : Lawful r) (ord : ∀ x y, lt x y = decide (w x < w y))
    (inj : ∀ x y, w x = w y → x = y) (nd : E.Nodup) :
    mass (skipCount E.length) (fun s => (splitProg r E s).cost lt) E ≤
      (skipCount E.length+1)^E.length * ((108 + 16*sampleDepth E.length)*E.length + 12) := by
  apply split_expected_at law ord inj nd
  · unfold skipCount
    have := Nat.two_pow_pos (sampleDepth E.length)
    omega
  exact Nat.lt_of_lt_of_le (heightOf_spec E.length)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (heightOf_spec (heightOf E.length))))

end LinearMatroid.Runnable
