import LinearMatroid.PrefixRows

/-! Combining small free answers into a single release. -/
namespace LinearMatroid.ReleaseFold
open Classical PrefixRows Freeze
variable {α β : Type}

/-- Releasing D with exactly the certified answer W preserves every prefix
test on the remaining rows. Q also includes any future members of W. -/
theorem retain {M : Rank α} {R P : Mask α}
    (ws : List α)
    (fresh : ∀ w t, (∃ l, ws = l ++ w::t) →
      M.r (join (join P (rows t)) R) <
        M.r (add w (join (join P (rows t)) R))) :
    Extend M R P (join P (rows ws)) := by
  induction ws with
  | nil =>
    rw [show join P (rows []) = P by funext x; simp [join,rows]]
    exact .nil _
  | cons w t ih =>
    rw [show join P (rows (w::t)) = add w (join P (rows t)) by
      funext x; simp [join,rows,add,or_left_comm]]
    exact .step w (ih (fun y u h => by
      obtain ⟨a,e⟩ := h
      exact fresh y u ⟨w::a,by simp [e]⟩)) (fresh w t ⟨[],rfl⟩)

/-- Every explanation for y must meet every pair returning y.
Two different rows with the same first answer cannot both avoid
the explanations of all the other returned winners. -/
theorem uniqueException (first : α → β) (second : α → α → β)
    (T : β → Mask α) (hit : ∀ i j, i ≠ j → first i = first j →
      second i j ≠ first i ∧ (T (second i j) i ∨ T (second i j) j))
    (i j : α) (same : first i = first j)
    (a : ∀ y, T y i → y = first i) (b : ∀ y, T y j → y = first j) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨d,h⟩ := hit i j ne same
  exact d (h.elim (a _) (fun u => (b _ u).trans same.symm))

/-- Singleton groups of size at most three allow arbitrary assignments
of secondary labels to groups witnessing them. Two assignments can
always use all three rows. -/
theorem triple (size extras : Nat) (lo : 1 ≤ size) (hi : size ≤ 3)
    (room : 1 + extras ≤ size) :
    extras = 0 ∨ extras = 1 ∧ 2 ≤ size ∨ extras = 2 ∧ size = 3 := by omega

theorem incidence (r singles pairs width mass : Nat)
    (count : 2*r ≤ mass + singles) (sub : singles ≤ pairs)
    (cap : mass ≤ width*pairs) :
    2*r ≤ (width+1)*pairs := by rw [Nat.succ_mul width pairs]; omega

/-- One step in the forest for a fixed unreleased winner. Keep at most
one representative per disjoint birth of a large class. -/
theorem shrink (a kept births t : Nat) (disjoint : births*(t+1) ≤ a)
    (reps : kept ≤ births) : kept*(t+1) ≤ a :=
  Nat.le_trans (Nat.mul_le_mul_right _ reps) disjoint

theorem iterate (a : Nat → Nat) (step : ∀ i, a (i+1)*3 ≤ a i) (k : Nat) :
    a k * 3^k ≤ a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (3^k),← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (step k)) ih
end LinearMatroid.ReleaseFold

namespace LinearMatroid.ReleaseFold
variable {α β : Type}

/-- If y is available in J even after deleting any one row, it needs
two distinct minimal releases there. With at most two globally,
availability in D then implies availability in the intersection. -/
theorem intersection (wins : Mask α → Prop) (term : Mask α → Prop)
    (get : ∀ S, wins S → ∃ A, term A ∧ Sub A S)
    (useTerm : ∀ A S, term A → Sub A S → wins S)
    (nonempty : ∀ A, term A → ∃ i, A i)
    (two : ∀ A B C, term A → term B → term C → A ≠ B → C = A ∨ C = B)
    (J D : Mask α) (inJ : wins J) (inD : wins D)
    (keep : ∀ i, J i → wins (fun j => J j ∧ j ≠ i)) :
    wins (fun j => J j ∧ D j) := by
  obtain ⟨A,a,s⟩ := get J inJ
  obtain ⟨i,u⟩ := nonempty A a
  obtain ⟨B,b,t⟩ := get _ (keep i (s i u))
  obtain ⟨C,c,v⟩ := get D inD
  have ne : A ≠ B := fun e => (t i (e ▸ u)).2 rfl
  apply useTerm C _ c
  intro j hj
  refine ⟨?_,v j hj⟩
  rcases two A B C a b c ne with rfl | rfl
  · exact s j hj
  · exact (t j hj).1

/-- Three common singleton nominees would need four different outputs
if the minimal pair releases of each label were disjoint. -/
theorem triangle (w a b c : β)
    (fresh : a ≠ w ∧ b ≠ w ∧ c ≠ w)
    (capacity : a = w ∨ b = w ∨ c = w ∨ a = b ∨ b = c ∨ a = c)
    (apart : a ≠ b ∧ b ≠ c ∧ a ≠ c) : False := by grind
end LinearMatroid.ReleaseFold
