import LinearMatroid.FlatSplit

/-! Count positive increments rather than the value of the function.
An unfinished queue has a reserve of one positive key per component. -/
namespace LinearMatroid.FlatSupport

theorem six {a b c d e f g : Nat}
    (ab : 8*b ≤ 7*a) (bc : 8*c ≤ 7*b) (cd : 8*d ≤ 7*c)
    (de : 8*e ≤ 7*d) (ef : 8*f ≤ 7*e) (fg : 8*g ≤ 7*f) :
    2*g ≤ a := by omega

/-- The first phase gives 128 bits per recurrent label. The second
phase charges a depth field only for edges marked at an executed cut. -/
theorem credit (m ell cuts c next r p W w V v : Nat)
    (old : W ≤ 2^c*w) (positive : 0 < v) (subset : v ≤ V)
    (minimal : ∀ j, V ≤ 2^j*v → next ≤ j)
    (population : 2^(p/6)*V ≤ 2^m*W)
    (witness : 2^(128*r)*w ≤ 2^(24*m+ell*cuts)*v) :
    next + 128*r + p/6 ≤ c + 25*m+ell*cuts := by
  let gain := 128*r + p/6
  let cap := c + 25*m+ell*cuts
  have eq : cap = m + c + (24*m+ell*cuts) := by
    unfold cap
    omega
  have combined : 2^gain * V ≤ 2^cap * v := by
    unfold gain
    rw [Nat.pow_add, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ population)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ old))
    rw [eq, Nat.pow_add, Nat.pow_add,
      Nat.mul_assoc _ _ v, Nat.mul_assoc (2^m)]
    rw [Nat.mul_left_comm (2^(128*r)), Nat.mul_left_comm (2^(128*r))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ witness)
  have small : gain ≤ cap := by
    have h := Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ subset) combined) positive
    exact Nat.not_lt.mp fun lt => Nat.not_lt.mpr h (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
  have red : V ≤ 2^(cap-gain)*v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos gain)
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le small]
    exact combined
  have := minimal _ red
  unfold gain cap at *
  omega


/-- A terminal with no continuing child spends at least one positive
key on final scans. Otherwise its children collectively start with at
least one component. Other pending components are unchanged. -/
theorem reserve {support roots other i j left kids finished : Nat}
    (before : roots = other + i)
    (after : support = left + finished)
    (enough : j ≤ kids + finished) (split : i ≤ j)
    (live : other + kids ≤ left) :
    (j-i) + (left - (other+kids)) ≤ support - roots := by omega

/-- The support budget pays both for marked edges and for ordered
terminal scans. This inequality applies also to unfinished prefixes. -/
inductive Run (ell : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | done (q c a d : Nat) : Run ell q c a d 0 0
  | step {q c a d m r p next cuts finished volume probes : Nat}
      (nonempty : 0 < m) (pending : m ≤ q)
      (spend : cuts ≤ a) (scan : finished ≤ d)
      (paid : next + 128*r + p/6 ≤ c + 25*m + ell*cuts)
      (rest : Run ell (q-m+r) next (a-cuts) (d-finished) volume probes) :
      Run ell q c a d (m+volume) (p+ell*finished+probes)

theorem total {ell n h a d volume probes : Nat}
    (run : Run ell n h a d volume probes) :
    volume + probes ≤ 6*(h + 128*n + ell*a + ell*d) := by
  induction run with
  | done => simp
  | @step q c a d m r p next cuts finished volume probes nonempty pending spend scan paid _ ih =>
    rw [Nat.mul_sub ell, Nat.mul_sub ell] at ih
    have := Nat.mul_le_mul_left ell spend
    have := Nat.mul_le_mul_left ell scan
    omega

end LinearMatroid.FlatSupport
