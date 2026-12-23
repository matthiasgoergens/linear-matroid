import Std

/-!
Local inequalities for one-sided optimisation. These lemmas deliberately
separate deterministic arithmetic from the sampling and soft heap theorems.
-/
namespace LinearMatroid

/-- The number at most a threshold obeys the same inequality after a meld. -/
theorem meld_count {s₁ s₂ h₁ h₂ : Nat} (a : s₁ ≤ h₁) (b : s₂ ≤ h₂) :
    s₁ + s₂ ≤ h₁ + h₂ := Nat.add_le_add a b

/-- For a soft min-heap count keys at most the threshold. Popping a minimum
removes one such key if present. Further key increases only lower the count. -/
theorem pop_count {s h next : Nat} (before : s ≤ h) (raises : next ≤ s - 1) :
    next ≤ h - 1 := by omega

/-- At any threshold the count after keeping the heaviest cap items in
a hard heap is exactly the capped count. -/
theorem truncate_count {above total cap : Nat} (valid : above ≤ total) :
    above - ((total - cap) - (total - above)) = min above cap := by omega

/-- In the high rank branch, contract all certified survivors. -/
theorem dense_drop {n r bad : Nat} (high : n ≤ 8*r) (err : 16*bad ≤ n) :
    16 * (n - (r - bad)) ≤ 15 * n := by omega

/-- For a uniform floor(n/2)-subset, the double-counting bound on expected
survivors is r*(n+1)/(floor(n/2)+1). This proves the cleared inequality. -/
theorem sample_ratio (n r : Nat) :
    r * (n+1) ≤ 2*r * (n/2+1) := by
  rw [Nat.mul_comm 2 r, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Below the rank threshold, the sum of the child sizes in expectation
is at most 3n/4. Here u is the sum of filtered sizes over m samples. -/
theorem sparse_drop {n r m u : Nat} (low : 8*r < n) (filter : u ≤ m*(2*r)) :
    4 * (m*(n/2) + u) ≤ m*(3*n) := by
  refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left filter _)) ?_
  rw [← Nat.mul_add, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The sample itself contains at most r kept items, so in the sparse
branch even a worst-case filter result is strictly smaller. -/
theorem filter_strict {n r kept : Nat} (low : 8*r < n) (pos : 0 < r)
    (inside : kept ≤ n - n/2 + r) : kept < n := by omega

/-- Induction for a comparison budget of 16 per unit of local cost. -/
theorem budget_step {n m children : Nat} (shrink : 16*children ≤ 15*(m*n)) :
    m*n + 16*children ≤ 16*(m*n) := by omega

end LinearMatroid
