import Std

/-! Integer alphabetic codes for the positive insertion gaps in a list
of possible permutations. A cell at depth d has width 1 / 2^d. -/
namespace LinearMatroid.RowCode

def depth (total mass : Nat) := (total / mass).log2 + 2
def index (total left mass : Nat) :=
  (left * 2 ^ depth total mass + total - 1) / total

theorem scale {t m : Nat} (hm : 0 < m) (ht : m ≤ t) :
    2*t ≤ m * 2 ^ depth t m ∧ m * 2 ^ depth t m ≤ 4*t := by
  have q := Nat.div_add_mod t m
  have r := Nat.mod_lt t hm
  have nz : t / m ≠ 0 := by
    intro e
    rw [e,Nat.mul_zero] at q
    omega
  have a := Nat.mul_le_mul_left m (Nat.log2_self_le nz)
  have b := Nat.mul_le_mul_left m (Nat.lt_log2_self (n := t / m))
  rw [Nat.mul_succ] at b
  simp only [depth, Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc] at b ⊢
  omega

/-- The dyadic cell fits entirely inside the gap's share of the
candidate rows. Consecutive gaps may meet only at endpoints. -/
theorem fits {t l m : Nat} (hm : 0 < m) (ht : l+m ≤ t) :
    l * 2 ^ depth t m ≤ t * index t l m ∧
    t * (index t l m + 1) ≤ (l+m) * 2 ^ depth t m := by
  have a := (scale hm (show m ≤ t by omega)).1
  have q := Nat.div_add_mod (l * 2 ^ depth t m + t - 1) t
  have r := Nat.mod_lt (l * 2 ^ depth t m + t - 1) (show 0 < t by omega)
  unfold index
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

inductive Path : Nat → Nat → Nat → Nat → Prop where
  | done (t : Nat) : Path t t 0 0
  | step {t m u k d : Nat} (hm : 0 < m) (ht : m ≤ t) (rest : Path m u k d) :
      Path t u (k+1) (depth t m + d)

theorem product {t u k d : Nat} (p : Path t u k d) :
    u * 2^d ≤ t * 2^(2*k) := by
  induction p with
  | done => simp
  | @step t m u k d hm ht _ ih =>
    have h := Nat.mul_le_mul_right (2 ^ depth t m) ih
    have g := Nat.mul_le_mul_right (2 ^ (2*k)) (scale hm ht).2
    rw [Nat.pow_add, Nat.mul_add 2 k, Nat.mul_one, Nat.pow_add]
    grind

theorem overhead {t h k d : Nat} (p : Path t 1 k d) (size : t ≤ 2^h) :
    d ≤ h + 2*k := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  have a := product p
  rw [Nat.one_mul] at a
  rw [Nat.pow_add]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ size)

end LinearMatroid.RowCode
