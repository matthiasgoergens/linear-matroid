import LinearMatroid.WindowBatch

/-! One seed across noisy binary forks. The large-window budget
is compared to a capped sum on the same unbalanced tree. -/
namespace LinearMatroid.WindowSeeds
open WindowBatch

def big (t d : Nat) : Tree → Nat
  | .leaf => 0
  | .fork a b => big t d a + big t d b +
      min (min (size a) (size b) / t) (2*d+1)

theorem forkCharge (s t d j : Nat) (cap : t*(2*d+1) ≤ 2^j) :
    t * min (s/t) (2*d+1) ≤ min s (2^j) := by
  rw [Nat.le_min]; constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) (Nat.mul_div_le s t)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) cap

theorem capped (t d j : Nat) (cap : t*(2*d+1) ≤ 2^j) (x : Tree) :
    t * big t d x ≤ fixed j x := by
  induction x with
  | leaf => simp [big,fixed]
  | fork a b ha hb =>
    simp only [big,fixed,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add ha hb) (forkCharge _ _ _ _ cap)

theorem budget (t d j : Nat) (cap : t*(2*d+1) ≤ 2^j) (x : Tree) :
    t * big t d x ≤ size x * (1+j) := by
  have h := fixedCost j x
  unfold credit at h
  have := capped t d j cap x
  have := Nat.mul_le_mul_left (size x) (show 1 + min (size x).log2 j ≤ 1+j by omega)
  omega

/-- A wrong large fork makes the window dense in deletions of
this colour. If the cap is active no such mistake can happen. -/
theorem colour (s t d w : Nat) (pt : 0 < t) (large : t ≤ s)
    (clean : w ≤ d) (wrong : min (s/t) (2*d+1) ≤ 2*w) :
    2*s ≤ 8*(t*w) := by
  have q : 1 ≤ s/t := (Nat.le_div_iff_mul_le pt).mpr (by simpa)
  have h := Nat.div_add_mod s t
  have m := Nat.mod_lt s pt
  have z := Nat.mul_le_mul_left t (show s/t+1 ≤ 4*w by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm t 4] at z
  omega

/-- Union over at most 2^((j+1)w + j*l) choices of masks and
bad seeds, with the majority tail 2^(-k*l). -/
theorem exponent (j w l : Nat) (many : w < (j+1)^2*l) :
    (j+1)*w + j*l + 3*(j+1) ≤ (8*(j+1)^3)*l := by
  have pw : 0 < l := by
    by_cases h : l = 0
    · simp [h] at many
    omega
  have a := Nat.mul_le_mul_left (j+1) (Nat.le_of_lt many)
  rw [← Nat.mul_assoc,← Nat.pow_succ'] at a
  change (j+1)*w ≤ (j+1)^3*l at a
  have b := Nat.le_mul_of_pos_right (j+1) pw
  have c := Nat.mul_le_mul_right l (show j+1 ≤ (j+1)^3 from
    Nat.le_self_pow (by decide) _)
  rw [Nat.add_mul,Nat.one_mul] at b c
  rw [Nat.mul_assoc 8]
  omega

/-- An inclusion-minimal interval cover has multiplicity at most two. -/
theorem redundant (a b c A B C x : Nat)
    (ab : a ≤ b) (far : B ≤ C)
    (shared : c ≤ x ∧ x < A) (y : Nat) (inside : b ≤ y ∧ y < B) :
    (a ≤ y ∧ y < A) ∨ (c ≤ y ∧ y < C) := by omega


def reserve (x : Nat) := 2*x^3 + 6*x^2 + 18*x + 26

theorem pay (x : Nat) : 2 * reserve x = 2*x^3 + reserve (x+1) := by
  unfold reserve
  grind

def count (r : Nat) : Tree → Nat
  | .leaf => 0
  | .fork a b => count r a + count r b + if r ≤ min (size a) (size b) then 1 else 0

theorem separated (r : Nat) (x : Tree) :
    count r x * r + min (size x) r ≤ size x := by
  induction x with
  | leaf => simp [count,size]; omega
  | fork a b ha hb =>
    simp only [count,size,Nat.add_mul]
    split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

/-- Conditioning on the cheapest two thirds allows
increased error in the dyadic fixed-batch obstruction. -/
theorem hide (d k gap e f : Nat) (budget : k ≤ d) (large : 210*d ≤ gap)
    (pos : 0 < d) (triangle : gap ≤ k+e+f+k) : 98*d < e ∨ 98*d < f := by omega

end LinearMatroid.WindowSeeds
