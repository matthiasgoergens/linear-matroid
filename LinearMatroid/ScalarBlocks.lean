import Std

/-! Replicating a greedy bit by restriction of scalars.
The linear-algebra input is the rank identity on unions of blocks. -/
namespace LinearMatroid.ScalarBlocks

/-- Every prefix inside the current block has forced rank. Here u and v
are ranks of the old prefix and of the enlarged one in the source.
The increment is at most the number of new labels on either side. -/
theorem inside (u v t i r : Nat) (step : u ≤ v ∧ v ≤ u+1) (size : i ≤ t)
    (mono : t*u ≤ r ∧ r ≤ t*v)
    (one : r ≤ t*u+i ∧ t*v ≤ r+(t-i)) :
    r = t*u+i*(v-u) := by
  rcases (show v = u ∨ v = u+1 by omega) with e|e
  · subst v; simp; omega
  · subst v; rw [Nat.mul_add, Nat.mul_one] at one
    simp; omega

theorem surplus (u v t i p : Nat) (step : u ≤ v ∧ v ≤ u+1) (size : i ≤ t)
    (before : 2*u ≤ p) (after : 2*v ≤ p+1) :
    2*(t*u+i*(v-u)) ≤ t*p+i := by
  rcases (show v = u ∨ v = u+1 by omega) with e|e
  · subst v
    have := Nat.mul_le_mul_left t before
    grind
  · subst v
    have := Nat.mul_le_mul_left t after
    grind

/-- Counts are numbers of selected coordinates per source label. -/
def layer (xs : List Nat) (i : Nat) := (xs.filter (i < ·)).length

theorem layers (xs : List Nat) (t : Nat) (bound : ∀ x ∈ xs, x ≤ t) :
    ((List.range t).map (layer xs)).sum = xs.sum := by
  induction xs with
  | nil =>
    clear bound
    induction t with
    | zero => simp
    | succ t ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [layer]
  | cons x xs ih =>
    have le := bound x (by simp)
    have rest := ih (by grind)
    have aux (s : Nat) :
        ((List.range s).map (layer (x::xs))).sum =
          ((List.range s).map (layer xs)).sum + min x s := by
      induction s with
      | zero => simp
      | succ s h =>
        rw [List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append, h]
        by_cases lt : s < x <;> simp [layer, lt] <;> omega
    rw [aux, rest, Nat.min_eq_left le, List.sum_cons, Nat.add_comm]

/-- If every layer has a weak majority on the basis side, then
equality of totals forces equality in every layer. -/
theorem tight (rows cols : List Nat) (t : Nat)
    (r : ∀ x ∈ rows, x ≤ t) (c : ∀ x ∈ cols, x ≤ t)
    (maj : ∀ i < t, layer cols i ≤ layer rows i)
    (eq : rows.sum = cols.sum) :
    ∀ i < t, layer rows i = layer cols i := by
  have aux (l : List Nat) (h : ∀ i ∈ l, i < t) :
      ((l.map (layer cols)).sum ≤ (l.map (layer rows)).sum) ∧
      ((l.map (layer rows)).sum = (l.map (layer cols)).sum →
        ∀ i ∈ l, layer rows i = layer cols i) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a := maj i (h i (by simp))
      have ⟨b,d⟩ := ih (by grind)
      simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
      grind
  have e := (aux (List.range t) (by simp)).2
  rw [layers rows t r, layers cols t c] at e
  simpa using e eq

/-- The diagonal and cyclic successor supports force a saturated
coordinate subset to be empty or full. -/
theorem cycle (t : Nat) (S : Nat → Prop)
    (next : ∀ i, i+1 < t → S i → S (i+1))
    (wrap : ∀ i, i+1 = t → S i → S 0)
    (j : Nat) (hj : j < t) (inS : S j) :
    ∀ i < t, S i := by
  have walk (a : Nat) (ha : S a) (b : Nat) (lt : a ≤ b) (hi : b < t) : S b := by
    induction b with
    | zero => have : a = 0 := by omega
              exact this ▸ ha
    | succ b ih =>
      by_cases h : a = b+1
      · exact h ▸ ha
      · exact next b hi (ih (by omega) (by omega))
  intro i hi
  exact walk 0 (wrap (t-1) (by omega) (walk j inS (t-1) (by omega) (by omega))) i (Nat.zero_le _) hi

end LinearMatroid.ScalarBlocks
