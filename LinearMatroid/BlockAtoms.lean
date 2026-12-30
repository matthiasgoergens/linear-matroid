import LinearMatroid.Freeze

/-! Recover the local rank function of a hidden block from a tight
interval without knowing which other blocks precede it. -/
namespace LinearMatroid.BlockAtoms
open Freeze
variable {α : Type}

/-- Giving extra predecessors can only lower the rank increment.
Equality on the whole block implies equality on every subset. -/
theorem restrictGain (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (U V X S : Mask α) (uv : Sub U V) (sx : Sub S X)
    (eq : M.r (join U X) + M.r V = M.r (join V X) + M.r U) :
    M.r (join U S) + M.r V = M.r (join V S) + M.r U := by
  have a := dr M xs full uv S
  have h : Sub (join U S) (join V S) := fun i t => t.imp_left (uv i)
  have b := dr M xs full h X
  have r (P : Mask α) : join (join P S) X = join P X := by
    funext i
    have := sx i
    simp only [join]
    grind
  rw [r V,r U] at b
  omega

/-- A smallest tight predecessor can replace the original prefix. -/
theorem decode (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (q a : Nat) (positive : 0 < q) (U V X S : Mask α)
    (uv : Sub U V) (sx : Sub S X)
    (small : q * M.r (join U X) = q * M.r U + a)
    (large : q * M.r (join V X) = q * M.r V + a) :
    M.r (join U S) - M.r U = M.r (join V S) - M.r V := by
  have e : M.r (join U X) + M.r V = M.r (join V X) + M.r U := by
    apply Nat.eq_of_mul_eq_mul_left positive
    rw [Nat.mul_add,Nat.mul_add,small,large]
    omega
  have := restrictGain M xs full U V X S uv sx e
  omega

end LinearMatroid.BlockAtoms
