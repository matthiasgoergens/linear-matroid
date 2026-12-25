import Std

/-! After a direct sum split, several child spans may cross one gap.
Measure their aggregate size, allowing arbitrary overlap. -/
namespace LinearMatroid.Checkpoint

structure Split where
  parent : Nat
  left : Nat
  right : Nat
  halfL : 2*left ≤ parent
  halfR : 2*right ≤ parent
  crossesLeft : Bool
  crossesRight : Bool
  exclusive : crossesLeft = true → crossesRight = false

def retained (s : Split) : Nat :=
  (if s.crossesLeft then s.left else 0) + (if s.crossesRight then s.right else 0)

theorem half (s : Split) : 2 * retained s ≤ s.parent := by
  have := s.exclusive
  have := s.halfL
  have := s.halfR
  unfold retained
  split <;> split <;> simp_all

theorem aggregate (ss : List Split) :
    2 * (ss.map retained).sum ≤ (ss.map Split.parent).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (half s) ih

/-- Weighted incidence at level t. Total weight is normalised to W.
Each entry records mass and the number of buffers' labels at this gap. -/
theorem integrate (t m : Nat) (entries : List (Nat × Nat))
    (cap : ∀ p ∈ entries, p.2 * 2^t ≤ m) :
    (entries.map (fun p => p.1*p.2)).sum * 2^t ≤
      (entries.map Prod.fst).sum * m := by
  induction entries with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (cap p (by simp)))
      (ih (fun q h => cap q (by simp [h])))

theorem far (count incidence W m j : Nat) (pos : 0 < W)
    (large : count * W ≤ incidence * 2^j)
    (cap : incidence * 2^(j+j) ≤ W*m) :
    count * 2^j ≤ m := by
  rw [Nat.pow_add, ← Nat.mul_assoc] at cap
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, Nat.mul_comm W count]
  exact Nat.le_trans (Nat.mul_le_mul_right _ large) cap

end LinearMatroid.Checkpoint
