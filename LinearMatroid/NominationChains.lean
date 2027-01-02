import Std

/-! Reusing nominations in reciprocal elimination. Prices in the first
lemma are ranks, reversed for a column query. In the path lemmas
score is larger for better targets on either shore. -/
namespace LinearMatroid.NominationChains

/-- Only the disappearing target can invalidate a surviving row's
nomination. Apply also to the transpose with reversed order. -/
theorem keep (E N : Nat → Nat → Prop) (x y u v : Nat)
    (change : ∀ j, j ≠ y → ¬ (N u j ↔ E u j) → E u y ∧ E x j)
    (best : ∀ j, E x j → y ≤ j)
    (old : ∀ j, E u j → v ≤ j)
    (edge : E u v) (survive : v ≠ y) :
    N u v ∧ ∀ j, j ≠ y → N u j → v ≤ j := by
  grind

variable {α : Type} (f : α → α) (score : α → Nat)

def walk (f : α → α) (a : α) : Nat → α
  | 0 => a
  | i+1 => f (walk f a i)

def height (f : α → α) (score : α → Nat) (a : α) :=
  score a + score (f a)

/-- A functional graph with strict two-step improvement outside
reciprocal pairs is a forest after cutting the pairs. -/
theorem rise (step : ∀ a, f (f a) ≠ a → score a < score (f (f a)))
    (a : α) (h : f (f a) ≠ a) :
    height f score a < height f score (f a) := by
  have := step a h
  unfold height
  omega

theorem fromLeaf (step : ∀ a, f (f a) ≠ a → score a < score (f (f a)))
    (a : α) (alive : f (f a) ≠ a) :
    ∃ b i, (∀ c, f c ≠ b) ∧ walk f b i = a := by
  by_cases h : ∃ c, f c = a
  · obtain ⟨c,hc⟩ := h
    have live : f (f c) ≠ c := by
      intro eq
      apply alive
      rw [← hc, eq]
    have dec := rise f score step c live
    rw [hc] at dec
    obtain ⟨b,i,hb,hi⟩ := fromLeaf step c live
    exact ⟨b,i+1,hb,by rw [walk,hi,hc]⟩
  · exact ⟨a,0,by simpa using h,rfl⟩
termination_by height f score a

theorem sorted (step : ∀ a, score a ≤ score (f (f a)))
    (b : α) (i k : Nat) :
    score (walk f b i) ≤ score (walk f b (i + 2*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + 2*(k+1) = i + 2*k + 2 by omega]
    exact Nat.le_trans ih (step _)

def dirty (f : α → α) (a : α) :=
  f (f a) ≠ a ∧ f (f (f a)) = f a

theorem stays (a : α) (h : f (f a) = a) (k : Nat) :
    f (f (walk f a k)) = walk f a k := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg f ih

/-- At most one refresh per leaf path. -/
theorem unique (b : α) (i j : Nat) (hi : dirty f (walk f b i))
    (hj : dirty f (walk f b j)) : i = j := by
  have stop : ∀ m n, dirty f (walk f b m) → m < n →
      f (f (walk f b n)) = walk f b n := by
    intro m n hm h
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : m = n
      · subst n; exact hm.2
      · exact congrArg f (ih (by omega))
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => hi.1 (stop j i hj h)))
    (Nat.le_of_not_gt (fun h => hj.1 (stop i j hi h)))

end LinearMatroid.NominationChains
