import LinearMatroid.IntervalWitness

/-! Local stability and accounting in notes/batches/ADAPTIVE_CUT.md. -/
namespace LinearMatroid.AdaptiveCut

variable {α : Type}

/-- A frozen interval contains all subsequent positions, including the
true one. A point has a singleton interval. -/
structure State (α : Type) where
  pos : α → Nat
  frozen : α → Nat → Prop
  now : α → Nat → Prop
  real : ∀ i, now i (pos i)
  nested : ∀ i p, now i p → frozen i p
  time : α → Nat

def Ready (s : State α) (D : α → α → Prop) (i : α) : Prop :=
  (∀ j, D i j → ∀ p, s.now i p → p < s.pos j) ∧
  (∀ j, D j i → ∀ p, s.now i p → s.pos j < p) ∧
  (∀ j, D i j → s.time j ≤ s.time i →
    ∀ p q, s.now i p → s.frozen j q → p < q) ∧
  (∀ j, D j i → s.time j ≤ s.time i →
    ∀ p q, s.now i p → s.frozen j q → q < p)

/-- Moving any set of ready keys simultaneously preserves every arc. -/
theorem stable (s : State α) (D : α → α → Prop)
    (truth : ∀ i j, D i j → s.pos i < s.pos j)
    (v : α → Nat) (legal : ∀ i, s.now i (v i))
    (moves : ∀ i, v i ≠ s.pos i → Ready s D i) :
    ∀ i j, D i j → v i < v j := by
  intro i j e
  by_cases hi : v i = s.pos i
  · rw [hi]
    by_cases hj : v j = s.pos j
    · rw [hj]; exact truth i j e
    exact (moves j hj).2.1 i e _ (legal j)
  by_cases hj : v j = s.pos j
  · rw [hj]; exact (moves i hi).1 j e _ (legal i)
  rcases Nat.le_total (s.time j) (s.time i) with h | h
  · exact (moves i hi).2.2.1 j e h _ _ (legal i) (s.nested j _ (legal j))
  exact (moves j hj).2.2.2 i e h _ _ (legal j) (s.nested i _ (legal i))

/-- A witness for a changing answer contains an unready key. -/
theorem unresolved {β : Type} (s : State α) (D : α → α → Prop)
    (truth : ∀ i j, D i j → s.pos i < s.pos j)
    (f : (α → Nat) → β)
    (cert : ∀ v, (∀ i, s.now i (v i)) → (∀ i j, D i j → v i < v j) → f v = f s.pos)
    (x y : α) (v : α → Nat) (legal : ∀ i, s.now i (v i))
    (only : ∀ i, v i ≠ s.pos i → i = x ∨ i = y)
    (diff : f v ≠ f s.pos) : ¬ (Ready s D x ∧ Ready s D y) := by
  intro h
  apply diff
  apply cert v legal
  apply stable s D truth v legal
  intro i ne
  rcases only i ne with rfl | rfl
  · exact h.1
  exact h.2

/-- A nearest successor is still inside whenever any successor is.
Reverse the position order for predecessors. -/
theorem pointer (lo p first other hi : Nat)
    (a : lo < p) (b : p < first) (c : first ≤ other) (d : other < hi) :
    lo < first ∧ first < hi := by omega

/-- The overhead for encoding activation times has already
been absorbed in the median account. Units can be scaled by a
common denominator. B includes the initial information and linear costs. -/
theorem budget (h V Z B n M : Nat)
    (start : V ≤ 6 * (n + h * Z))
    (info : 12 * h * Z ≤ B + V)
    (med : M ≤ B + V) :
    V ≤ 12 * n + B ∧ M ≤ 12 * n + 2 * B := by
  rw [Nat.mul_assoc 12 h Z] at info
  omega

end LinearMatroid.AdaptiveCut
