import LinearMatroid.LocalOrder

/-! D is a fixed resolution, j/D the guaranteed rank fraction.
All budget inequalities are cross-multiplied. -/
namespace LinearMatroid.FlatPrefix
open LocalOrder
variable {α : Type}

/-- A winner after restricting to a cheap prefix and then contracting
any part of it is a true winner. Only the cheaper tail need be retained. -/
theorem lift (M : Rank α) (A C : Mask α) (x : α) (t : List α)
    (inside : ∀ y ∈ t, A y)
    (win : pick M C (fun y => A y ∧ ¬ C y) x t) :
    takeItem M allItems x t := by
  refine ⟨trivial, Rank.smaller ?_ win.2⟩
  intro y hy
  by_cases h : C y
  · exact .inl h
  exact .inr ⟨hy.1,inside y hy.1,h⟩

/-- Compare a maximizer of (j+1)|C| - D r(C) with C union X. -/
theorem density (D j c x rc ru : Nat)
    (best : (j+1)*(c+x) + D*rc ≤ (j+1)*c + D*ru) :
    (j+1)*x ≤ D*(ru-rc) := by
  rw [Nat.mul_sub]
  rw [Nat.mul_add] at best
  omega

/-- A prefix beating the budget yields a large higher-density child.
c contracted labels, u retained labels. -/
theorem large (D j m c u r rc : Nat)
    (jump : j*(c+u) + 2*m < D*r) (fits : c+u ≤ m)
    (best : D*rc ≤ (j+1)*c) (rank : r ≤ rc+u) (le : r ≤ c+u) :
    m < D*u ∧ j < D := by
  have h := Nat.mul_le_mul_left D rank
  rw [Nat.mul_add] at h
  rw [Nat.mul_add] at jump
  rw [Nat.add_mul,Nat.one_mul] at best
  constructor
  · omega
  · apply Classical.byContradiction; intro contra
    have a := Nat.mul_le_mul_right (c+u) (show D ≤ j by omega)
    have b := Nat.mul_le_mul_left D le
    simp only [Nat.mul_add] at a b
    omega

/-- Across all density jumps the final size remains a fixed fraction. -/
inductive Descent (D : Nat) : Nat → Nat → Nat → Prop
  | stop (j m) : Descent D j m m
  | step {j m u v} (higher : j < D) (size : m ≤ D*u)
      (tail : Descent D (j+1) u v) : Descent D j m v

theorem retain {D j m v : Nat} (path : Descent D j m v) :
    m ≤ D^(D-j)*v ∨ D < j := by
  induction path with
  | stop j m =>
    by_cases h : D = 0
    · subst D; simp
    exact .inl (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  | @step j m u v higher size tail ih =>
    left
    have a := Nat.mul_le_mul_left D (ih.resolve_right (by omega))
    rw [show D-j = D-(j+1)+1 by omega,Nat.pow_succ,Nat.mul_comm _ D,Nat.mul_assoc]
    exact Nat.le_trans size a

/-- Rank inequality for partitioning the two copies into two independent
colours and the unused colour. x is the number of represented labels. -/
theorem packing (D j x r unused copies : Nat)
    (pos : 0 < D) (dense : j*x ≤ D*r)
    (reserve : 2*D*x ≤ 2*j*x + D*unused)
    (cap : copies ≤ 2*x) :
    copies ≤ 2*r + unused := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have := Nat.mul_le_mul_left D cap
  simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm] at *
  simp only [← Nat.mul_assoc] at *
  omega

/-- Propagate a checkpoint bound to an arbitrary prefix, even one
ending between the original label and its parallel copy. -/
theorem flat (D j m n boundary copies r width k rk : Nat)
    (checkpoint : D*r ≤ j*boundary + 2*m)
    (rounded : 2*j*boundary ≤ D*copies)
    (short : D*width ≤ m) (order : copies ≤ k)
    (step : rk ≤ r+width) (pad : m ≤ n) :
    D*(2*rk-k) ≤ 6*n := by
  have h := Nat.mul_le_mul_left D step
  have u := Nat.mul_le_mul_left D order
  rw [Nat.mul_sub]
  rw [Nat.mul_add] at h
  simp only [Nat.mul_comm,Nat.mul_left_comm] at rounded ⊢
  simp only [← Nat.mul_assoc] at rounded ⊢
  omega
end LinearMatroid.FlatPrefix
