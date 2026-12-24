import Std

/-! Sorting obstruction for the union of all small projections.
Zero-based probes. The nested rank formula subtracts the greatest
quota overflow, including zero. We compare overflows by upper bounds. -/
namespace LinearMatroid.UnionBarrier

def Bound (m i k : Nat) (c : Nat → Nat) (a d : Nat) : Prop :=
  i + k + a ≤ d + 1 ∧ ∀ j ≤ m, c j + min j (i+a) ≤ d + j

/-- Adding probe i increases rank exactly when an upper bound on
the new overflow is attained before the insertion. -/
def Wins (m i k : Nat) (c : Nat → Nat) : Prop :=
  ∃ d, Bound m i k c 1 d ∧ ∀ e, Bound m i k c 0 e → d ≤ e

theorem necessary {m i k : Nat} {c : Nat → Nat}
    (cap : ∀ j ≤ m, c j ≤ 2*j) (win : Wins m i k c) : k ≤ i := by
  obtain ⟨d,⟨root, chain⟩,least⟩ := win
  apply Classical.byContradiction; intro h
  have smaller : Bound m i k c 0 (d-1) := by
    constructor
    · omega
    intro j hj
    have := cap j hj
    have := chain j hj
    omega
  have := least _ smaller
  omega

def packed (i j : Nat) := 2 * min j i

theorem sufficient {m i k : Nat} (hi : i < m) (hk : k ≤ i) :
    Wins m i k (packed i) := by
  refine ⟨2*i, ⟨by omega, ?_⟩, ?_⟩
  · intro j _
    unfold packed
    omega
  · intro e h
    have := h.2 i (by omega)
    unfold packed at this
    omega

/-- Counts for the packed prefix are realised by retaining both
special labels in each of the first i groups and filling from common labels. -/
theorem fill {m i : Nat} (hi : i < m) :
    ∃ q, q ≤ 2*m ∧ packed i m + q = 2*m-1 ∧
      ∀ j ≤ m, packed i j ≤ 2*j := by
  unfold packed
  refine ⟨2*m-1-2*i, by omega, by omega, ?_⟩
  intro j _
  omega

/-- Two key assignments giving the same answer to a comparison still
give it under coordinatewise minimum. -/
theorem preserve {a b c d : Nat} (ab : a < b) (cd : c < d) :
    min a c < min b d := by omega

variable {α : Type}

def early (f : α → Nat) (i : Nat) (xs : List α) :=
  xs.countP (fun x => decide (f x < i))

private theorem mono (xs : List α) (f g : α → Nat) (i : Nat) :
    early f i xs ≤ early (fun x => min (f x) (g x)) i xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    unfold early at *
    simp only [List.countP_cons, decide_eq_true_eq] at *
    split <;> split <;> omega

theorem mixed (xs : List α) (f g : α → Nat) (i : Nat)
    (exactCount : early f i xs = i)
    (diff : ∃ x ∈ xs, g x < i ∧ i ≤ f x) :
    i < early (fun x => min (f x) (g x)) i xs := by
  suffices early f i xs < early (fun x => min (f x) (g x)) i xs by omega
  clear exactCount
  induction xs with
  | nil => simp at diff
  | cons x t ih =>
    have weak := mono t f g i
    by_cases h : g x < i ∧ i ≤ f x
    · unfold early at *
      simp only [List.countP_cons, decide_eq_true_eq] at *
      split <;> split <;> omega
    · have strict := ih (by
        obtain ⟨y,hy,prop⟩ := diff
        rcases List.mem_cons.mp hy with rfl | mem
        · exact (h prop).elim
        exact ⟨y,mem,prop⟩)
      unfold early at *
      simp only [List.countP_cons, decide_eq_true_eq] at *
      split <;> split <;> omega

end LinearMatroid.UnionBarrier

namespace LinearMatroid.UnionBarrier

theorem collision {α : Type} (xs : List α) (f g : α → Nat) (m i : Nat)
    (hi : i < m) (exactCount : early f i xs = i)
    (diff : ∃ x ∈ xs, g x < i ∧ i ≤ f x) :
    Wins m i (early f i xs) (packed i) ∧
      ∀ c, (∀ j ≤ m, c j ≤ 2*j) →
        ¬ Wins m i (early (fun x => min (f x) (g x)) i xs) c := by
  refine ⟨sufficient hi (Nat.le_of_eq exactCount), ?_⟩
  intro c cap win
  exact Nat.not_le_of_lt (mixed xs f g i exactCount diff) (necessary cap win)

end LinearMatroid.UnionBarrier
