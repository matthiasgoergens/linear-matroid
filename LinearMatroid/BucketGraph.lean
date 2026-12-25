import LinearMatroid.SharedQuota

namespace LinearMatroid.BucketGraph

/-- Counts out of N equally likely assignments. The second assumption
is the union bound over ordered pairs of errors, with slack. -/
theorem survival {N b t bad : Nat} (pos : 0 < b) (all : bad ≤ N)
    (pairs : b*b*bad ≤ t*t*N) : b*bad ≤ t*N := by
  cases Nat.le_total b t with
  | inl h => exact Nat.mul_le_mul h all
  | inr h =>
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans pairs (Nat.mul_le_mul_right N (Nat.mul_le_mul_right t h))

/-- In a row a unique error in a bucket must be its maximum.
Use the reverse order for the column version. -/
theorem isolated {α : Type} (key : α → Nat) (bucket : α → Nat) (row : Nat)
    (neighbour : α → Prop) (winner : Nat → α)
    (valid : ∀ y, neighbour y → neighbour (winner (bucket y)) ∧
      bucket (winner (bucket y)) = bucket y ∧ key y ≤ key (winner (bucket y)))
    (y : α) (mem : neighbour y) (err : row < key y)
    (miss : winner (bucket y) ≠ y) :
    ∃ z, neighbour z ∧ row < key z ∧ bucket z = bucket y ∧ z ≠ y := by
  obtain ⟨m,e,h⟩ := valid y mem
  exact ⟨_,m,Nat.lt_of_lt_of_le err h,e,miss⟩

/-- Simultaneously checking both extrema never retires an error. -/
theorem keep {x y rowMax colMin : Nat} (row : y ≤ rowMax)
    (col : colMin ≤ x) (err : x < y) : x < rowMax ∧ colMin < y := by omega

end LinearMatroid.BucketGraph
