import LinearMatroid.IdealDrops

/-! Comparisons against a public chain. -/
namespace LinearMatroid.FreeChain
open IdealDrops
variable {α : Type}

def put (x : α) (A : SetOf α) : SetOf α := fun y => y = x ∨ A y

/-- The greatest tight ideal avoiding x contains the proposed context.
The slack inequality uses only tightness before adjoining x. -/
theorem lower (s : Slack α) (x : α) (A Z : SetOf α)
    (a : s.legal (put x A)) (z : s.legal Z)
    (az : sub A Z) (off : ¬ Z x)
    (hz : s.cost Z = 0) :
    s.cost A ≤ s.cost (put x A) := by
  have h := s.sm a z
  have e : meet (put x A) Z = A := by
    funext y
    specialize az y
    unfold meet put
    grind
  rw [e] at h
  have := s.nonneg (s.cup a z)
  omega

/-- Dual inequality using the least tight ideal containing x. -/
theorem upper (s : Slack α) (x : α) (A Z : SetOf α)
    (a : s.legal A) (z : s.legal Z)
    (za : sub Z (put x A)) (onx : Z x)
    (hz : s.cost Z = 0) :
    s.cost (put x A) ≤ s.cost A := by
  have h := s.sm a z
  have e : join A Z = put x A := by
    funext y
    specialize za y
    unfold put at za
    unfold join put
    grind
  rw [e] at h
  have := s.nonneg (s.cap a z)
  omega

/-- Precedence propagation cannot pull a bad key past a required date
provided the same date was tested on all successors. -/
theorem propagate (before : α → α → Prop) (date : α → Nat)
    (raw moved : α → Nat)
    (trans : ∀ x y, before x y → date x ≤ date y)
    (witness : ∀ x, ∃ y, before x y ∧ moved x = raw y)
    (safe : ∀ x, date x ≤ raw x) (x : α) :
    date x ≤ moved x := by
  obtain ⟨y,h,e⟩ := witness x
  rw [e]
  exact Nat.le_trans (trans x y h) (safe y)

/-- Two-sided probes leave a quarter of the previous bad mass plus
a floor depending on the prior for a bad key. -/
theorem shrink (c b m v w : Nat) (hc : 1 ≤ c)
    (cost : b * (32*c*w) ≤ b * (3*c*v) + 4*m) :
    4 * (b * w) ≤ b * v + m := by
  have h := Nat.mul_le_mul_right m hc
  have e : b * (32*c*w) = 32*(c*(b*w)) := by ac_rfl
  have d : b * (3*c*v) = 3*(c*(b*v)) := by ac_rfl
  rw [e,d] at cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c by omega)
  rw [Nat.mul_add, Nat.mul_left_comm c 4]
  omega

end LinearMatroid.FreeChain
