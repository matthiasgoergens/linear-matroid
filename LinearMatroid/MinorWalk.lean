import LinearMatroid.ReleaseBatch

/-! A connected region of a minor update tree. Fixed contractions
and deletions are already applied. Old labels P stay free, labels
outside P may change arbitrarily between all three states. -/
namespace LinearMatroid.MinorWalk
open LocalOrder
variable {α : Type}

theorem trap (M : Rank α) (P C A : Mask α)
    (fixed : Sub P A) (away : ∀ y, C y → ¬ P y)
    (x : α) (t : List α) (old : P x) :
    (lower M P x t → pick M C A x t) ∧
    (pick M C A x t → upper M P x t) := by
  have lo : Sub (seen P t) (pool C A t) :=
    fun y h => .inr ⟨h.1, fixed y h.2⟩
  have hi : Sub (pool C A t) (pool (fun y => ¬ P y) P t) := by
    intro y hy
    rcases hy with a | a
    · exact .inl (away y a)
    · by_cases p : P y
      · exact .inr ⟨a.1,p⟩
      · exact .inl p
  have s := ReleaseBatch.sandwich M P _ x t old lo hi
  exact ⟨fun h => ⟨fixed x old,s.1 h⟩, fun h => s.2 h.2⟩

/-- The anchor restricted to old labels predicts both extremes.
Even the combined symmetric difference is at most the region size. -/
theorem errors (M : Rank α) (P C A : Mask α)
    (fixed : Sub P A) (away : ∀ y, C y → ¬ P y)
    (xs : List α) (full : ∀ x, x ∈ xs) (v : Nat)
    (small : M.r (fun y => ¬ P y) ≤ v) (mono : M.r P ≤ M.r allItems) :
    tally (fun x t => upper M P x t ∧ ¬ pick M C A x t) xs +
    tally (fun x t => P x ∧ pick M C A x t ∧ ¬ lower M P x t) xs ≤ v := by
  have same (ys : List α) :
      tally (fun x t => upper M P x t ∧ ¬ pick M C A x t) ys +
      tally (fun x t => P x ∧ pick M C A x t ∧ ¬ lower M P x t) ys =
      tally (fun x t => upper M P x t ∧ ¬ lower M P x t) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [tally]
      by_cases old : P x
      · have s := trap M P C A fixed away x t old
        by_cases a : pick M C A x t
        · simp [old,a,s.2 a] <;> split <;> split <;> grind
        · have h : ¬ lower M P x t := fun y => a (s.1 y)
          simp [old,a,h] <;> split <;> split <;> grind
      · have h : ¬ upper M P x t := fun y => old y.1
        simp [old,h]; omega
  rw [same]
  have := ReleaseBatch.compressed M P xs full v small mono
  omega

/-- A split into two connected edge clusters. Group centroid branches
until reaching one third, starting with the largest. -/
theorem balance (m a b : Nat) (pos : 2 ≤ m) (sum : m = a+b)
    (low : m ≤ 3*a) (high : 3*a ≤ 2*m) :
    0 < a ∧ 0 < b ∧ m ≤ 3*b ∧ 3*b ≤ 2*m ∧ a < m ∧ b < m := by omega

/-- Count
the volume of all failed descendants. For any partition of m tokens
into two children of size at least m/3, log base three drops by at
most one at either child. -/
theorem volume {a b i u v : Nat}
    (l : a*i ≤ u) (r : b*i ≤ v) :
    (a+b)*(i+1) ≤ (a+b)+u+v := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

end LinearMatroid.MinorWalk

namespace LinearMatroid.MinorWalk
/-- Count a failed test in a child once for each possible edge of
the parent which this failure forces us to interpolate. The other
child's draw is unrestricted. -/
theorem tickets (a b fa fb : Nat) (la : b ≤ 2*a) (lb : a ≤ 2*b) :
    (a+b)*(fa*b + a*fb) ≤ 3*(fa+fb)*(a*b) := by
  have x := Nat.mul_le_mul_right (fa*b) (show a+b ≤ 3*a by omega)
  have y := Nat.mul_le_mul_right (a*fb) (show a+b ≤ 3*b by omega)
  rw [Nat.mul_add,Nat.mul_add 3,Nat.add_mul (3*fa)]
  apply Nat.add_le_add
  · exact Nat.le_trans x (by apply Nat.le_of_eq; ac_rfl)
  · exact Nat.le_trans y (by apply Nat.le_of_eq; ac_rfl)

/-- Failure of all tests in a region implies failure on all its
descendants. Its mass pays a logarithm for every edge. -/
inductive Region : Nat → Nat → Prop
  | unit : Region 1 1
  | node {a b x y} (l : Region a x) (r : Region b y)
      (la : b ≤ 2*a) (lb : a ≤ 2*b) : Region (a+b) (a+b+x+y)

theorem mass {m s} (r : Region m s) (i : Nat) (h : 3^i ≤ m) :
    m*(i+1) ≤ s := by
  induction r generalizing i with
  | unit =>
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.pow_succ] at h
      have := Nat.pow_pos (a := 3) (n := i) (by decide)
      omega
  | node _ _ l r il ir =>
    cases i with
    | zero => simp; omega
    | succ i =>
      rw [Nat.pow_succ] at h
      exact volume (il i (by omega)) (ir i (by omega))

end LinearMatroid.MinorWalk
