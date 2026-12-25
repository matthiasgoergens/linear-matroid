import LinearMatroid.Flood

namespace LinearMatroid.EraseFlood
open Flood
variable {α : Type}

/-- Erased rows are marked bad before the traversal. No value of their
stamp can affect the recovered blocks, even on a malformed message. -/
theorem replaceStamp (edge allowed : α → α → Prop) (active bad : α → Prop)
    (s u : α → Nat) (same : ∀ y, ¬bad y → s y = u y)
    (t : Nat) (root v : α)
    (h : Reach edge active bad s t allowed root v) :
    Reach edge active bad u t allowed root v := by
  induction h with
  | seed => exact .seed
  | back _ e a ih => exact .back ih e a
  | @forth x y _ e a ih =>
    apply Reach.forth ih e
    rcases a with ⟨g,l⟩ | ok
    · exact .inl ⟨g, (same y g) ▸ l⟩
    · exact .inr ok

/-- A comparison with anchor t asks whether the slot is at least t.
When both answers remain possible, the bin index is recoverable from
the threshold alone. -/
theorem recoverBin (bin : Nat → Nat)
    (mono : ∀ i j, i ≤ j → bin i ≤ bin j)
    (lo hi t z : Nat) (left : lo < t) (right : t ≤ hi)
    (a : bin lo = z) (b : bin hi = z) :
    bin t = z ∧ bin (t-1) = z := by
  have := mono lo t (by omega)
  have := mono t hi right
  have := mono lo (t-1) (by omega)
  have := mono (t-1) hi (by omega)
  omega

/-- Scaled mass inequality. A decoder assigning mass W can save a
factor B on each erased reply relative to a product reference Q.
A is the reciprocal advice mass and S the denominator of the erased
reply probability. -/
theorem massGain (B R A W Q kept erased S : Nat) (pos : 0 < S)
    (factor : Q * S = kept * erased)
    (small : B^R * erased ≤ S)
    (decode : kept ≤ W * A) :
    B^R * Q ≤ W * A := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc, factor, Nat.mul_left_comm]
  exact Nat.mul_le_mul decode small

/-- For integer-scaled expectations. N denotes n times the probability
denominator, D the scaled dependence charge. -/
theorem abortCharge (N D C R T J failures : Nat)
    (cost : 65536 * (C*R) ≤ D + 5*N + 3*(C*R+C*T) + C*J)
    (patch : J ≤ 2*(R+T))
    (exceptions : 1024*(C*T) ≤ N)
    (abort : failures ≤ 96*(R+T)) :
    C*failures ≤ N + D := by
  have a := Nat.mul_le_mul_left C patch
  have b := Nat.mul_le_mul_left C abort
  rw [Nat.mul_left_comm C 2, Nat.mul_add] at a
  rw [Nat.mul_left_comm C 96, Nat.mul_add] at b
  omega

end LinearMatroid.EraseFlood

namespace LinearMatroid.EraseFlood

/-- The withheld rows can include successful probes. It suffices to
recover one rare reply per group, drawing the others conditionally.
Z and H are scaled counts of withheld rows and representatives. -/
theorem bufferCharge (N D C Z H T J failures g : Nat)
    (cost : 65536 * (C*(g*H)) ≤ D + 5*N + 4*(C*Z+C*T) + C*J)
    (size : Z ≤ g*H)
    (patch : J ≤ 2*(Z+T))
    (exceptions : 1024*(C*T) ≤ N)
    (abort : failures ≤ 96*(Z+T)) :
    C*failures ≤ N + D := by
  have z := Nat.mul_le_mul_left C size
  have a := Nat.mul_le_mul_left C patch
  have b := Nat.mul_le_mul_left C abort
  rw [Nat.mul_left_comm C 2, Nat.mul_add] at a
  rw [Nat.mul_left_comm C 96, Nat.mul_add] at b
  omega

end LinearMatroid.EraseFlood
