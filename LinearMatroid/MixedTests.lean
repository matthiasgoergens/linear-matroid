import LinearMatroid.IntervalFactor

/-! Capacity of the three fixed tests on the recursive pattern. -/
namespace LinearMatroid.MixedTests
open IntervalFactor

def total : (n : Nat) → (Idx n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => total n (fun i => f (.inl i)) + total n (fun i => f (.inr (.inl i))) +
      axisSum n (fun i => f (.inr (.inr i)))
where
  axisSum : (n : Nat) → (Axis n → Nat) → Nat
    | 0, f => f ()
    | n+1, f => axisSum n (fun i => f (.inl i)) + axisSum n (fun i => f (.inr i))

theorem axisBound (n : Nat) (f : Axis n → Nat) (h : ∀ i, f i ≤ 1) :
    total.axisSum n f ≤ 2^n := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [total.axisSum,Nat.pow_succ]
    have a := ih (fun i => f (.inl i)) (fun i => h _)
    have b := ih (fun i => f (.inr i)) (fun i => h _)
    omega

private theorem addZeros {a b : Nat} (ha : a = 0) (hb : b = 0) : a + b = 0 := by omega

theorem zeroAxis (n : Nat) (f : Axis n → Nat) (h : ∀ i, f i = 0) :
    total.axisSum n f = 0 := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact addZeros
      (ih (fun i => f (.inl i)) (fun i => h _)) (ih (fun i => f (.inr i)) (fun i => h _))

theorem zeroTotal (n : Nat) (f : Idx n → Nat) (h : ∀ i, f i = 0) : total n f = 0 := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact addZeros (addZeros
      (ih (fun i => f (.inl i)) (fun i => h _)) (ih (fun i => f (.inr (.inl i))) (fun i => h _)))
      (zeroAxis n (fun i => f (.inr (.inr i))) (fun i => h _))

def Ordered (n : Nat) (f p : Idx n → Nat) :=
  ∀ i j, f i ≠ 0 → f j ≠ 0 → i ≠ j → C n i j ∨ D n i j → p i < p j

theorem triangular (n : Nat) (f p : Idx n → Nat) (h : ∀ i, f i ≤ 1)
    (ok : Ordered n f p) : total n f ≤ 2^n := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    let l : Idx n → Idx (n+1) := Sum.inl
    let r : Idx n → Idx (n+1) := fun i => .inr (.inl i)
    let t : Axis n → Idx (n+1) := fun i => .inr (.inr i)
    have a := ih (fun i => f (l i)) (fun i => p (l i)) (fun i => h _) (by
      intro i j x y ne e
      exact ok _ _ x y (fun a => ne (Sum.inl.inj a)) e)
    have b := ih (fun i => f (r i)) (fun i => p (r i)) (fun i => h _) (by
      intro i j x y ne e
      exact ok _ _ x y (fun a => ne (Sum.inl.inj (Sum.inr.inj a))) e)
    have c := axisBound n (fun i => f (t i)) (fun i => h _)
    rw [Nat.pow_succ]
    change total n (fun i => f (l i)) + total n (fun i => f (r i)) +
      total.axisSum n (fun i => f (t i)) ≤ _
    by_cases hl : ∀ i, f (l i) = 0
    · have := zeroTotal n _ hl
      omega
    by_cases hr : ∀ i, f (r i) = 0
    · have := zeroTotal n _ hr
      omega
    obtain ⟨i,x⟩ := Classical.not_forall.mp hl
    obtain ⟨j,y⟩ := Classical.not_forall.mp hr
    have ht : ∀ k, f (t k) = 0 := by
      intro k
      apply Classical.byContradiction
      intro z
      have lr := ok _ _ x y (fun h => by cases h) (Or.inl (show True from trivial))
      have rt := ok _ _ y z (fun h => by cases h) (Or.inr (show True from trivial))
      have tl := ok _ _ z x (fun h => by cases h) (Or.inr (show True from trivial))
      omega
    have := zeroAxis n _ ht
    omega

/-- A test meeting each group in at most one index. -/
def Sparse : (n : Nat) → (Idx n → Nat) → Prop
  | 0, f => f () ≤ 1
  | n+1, f => Sparse n (fun i => f (.inl i)) ∧ Sparse n (fun i => f (.inr (.inl i))) ∧
      total.axisSum n (fun i => f (.inr (.inr i))) ≤ 1

theorem chains (n : Nat) (f : Idx n → Nat) (h : Sparse n f) :
    total n f + 1 ≤ 2 * 2^n := by
  induction n with
  | zero => exact Nat.add_le_add_right (show f () ≤ 1 from h) 1
  | succ n ih =>
    rw [Sparse] at h
    have a := ih _ h.1
    have b := ih _ h.2.1
    rw [total,Nat.pow_succ]
    omega

theorem cover (n m : Nat) (cap : size n ≤ m * (2 * 2^n)) : n + 2 ≤ 4 * m := by
  have h := Nat.mul_le_mul_left 2 cap
  rw [count,← Nat.mul_assoc,← Nat.mul_assoc,show 2*m*2 = 4*m by omega] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

end LinearMatroid.MixedTests
