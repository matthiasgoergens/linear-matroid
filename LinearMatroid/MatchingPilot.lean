import LinearMatroid.Repair

namespace LinearMatroid.MatchingPilot
open Classical Repair
noncomputable section
variable {R C : Type}

/-- Greedy scan of a public list of active edges. Only enabled rows
participate. A state records the endpoints already matched. -/
structure State (R C : Type) where
  left : Mask R
  right : Mask C

def scan (s : Mask R) : List (R × C) → State R C → State R C
| [], a => a
| (i,j)::es, a =>
  if s i ∧ ¬a.left i ∧ ¬a.right j then
    scan s es ⟨add i a.left, add j a.right⟩
  else scan s es a

theorem persists (s : Mask R) (es : List (R × C)) (a : State R C)
    (i : R) (h : a.left i) : (scan s es a).left i := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    rw [scan]
    split
    · exact ih _ (.inr h)
    · exact ih _ h

/-- Enabling a previously absent row either matches it or leaves
the entire outcome unchanged, even with ties in the public schedule
resolved arbitrarily in advance. -/
theorem stable (s : Mask R) (es : List (R × C)) (a : State R C) (i : R)
    (miss : ¬(scan (add i s) es a).left i) :
    scan (add i s) es a = scan s es a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    rw [scan] at miss
    rw [scan, scan]
    by_cases h : add i s x ∧ ¬a.left x ∧ ¬a.right y
    · rw [ite_eq_left h] at miss ⊢
      have ne : x ≠ i := by
        intro eq
        subst x
        exact miss (persists _ _ _ _ (.inl rfl))
      rw [ite_eq_left (show s x ∧ ¬a.left x ∧ ¬a.right y from
        ⟨h.1.resolve_left ne,h.2⟩)]
      exact ih _ miss
    · rw [ite_eq_right h] at miss ⊢
      rw [ite_eq_right (show ¬(s x ∧ ¬a.left x ∧ ¬a.right y) from
        fun e => h ⟨.inr e.1,e.2⟩)]
      exact ih _ miss

theorem covers (s : Mask R) (es : List (R × C)) (a : State R C)
    (i : R) (j : C) (e : (i,j) ∈ es) (on : s i) :
    (scan s es a).left i ∨ (scan s es a).right j := by
  induction es generalizing a with
  | nil => simp at e
  | cons head es ih =>
    rcases head with ⟨x,y⟩
    rcases List.mem_cons.mp e with eq | tail
    · cases eq
      have keep (b : State R C) (h : b.left i ∨ b.right j) :
          (scan s es b).left i ∨ (scan s es b).right j := by
        clear ih a e
        induction es generalizing b with
        | nil => exact h
        | cons z zs step =>
          rcases z with ⟨u,v⟩
          rw [scan]
          split
          · exact step _ (h.imp Or.inr Or.inr)
          · exact step _ h
      rw [scan]
      split
      · exact keep _ (.inl (.inl rfl))
      · apply keep; grind
    · rw [scan]
      split <;> exact ih _ tail

def pending (es : List (R × C)) (a : State R C) (s : Mask R) (i : R) :=
  ¬ s i ∧ ∃ j, (i,j) ∈ es ∧ ¬ (scan s es a).right j

theorem hit (es : List (R × C)) (a : State R C) (s : Mask R) (i : R)
    (h : pending es a s i) : (scan (add i s) es a).left i := by
  obtain ⟨_,j,e,free⟩ := h
  apply Classical.byContradiction; intro miss
  apply free
  rw [← stable s es a i miss]
  exact (covers _ es a i j e (.inl rfl)).resolve_left miss

/-- The factor c is the odds against a row being sampled. The
right side counts only rows matched in the actual pilot. -/
theorem odds (es : List (R × C)) (a : State R C) (xs : List R) (nd : xs.Nodup)
    (i : R) (hi : i ∈ xs) (c : Nat) :
    massD c xs (fun s => if pending es a s i then 1 else 0) ≤
    c * massD c xs (fun s => if s i ∧ (scan s es a).left i then 1 else 0) := by
  let f := fun s => if (scan (add i s) es a).left i then 1 else 0
  let g := fun s => if s i ∧ (scan s es a).left i then 1 else 0
  have eq := coin c xs nd i hi f (fun s => by
    have e : add i (add i s) = add i s := by funext x; simp [add]
    unfold f; rw [e])
  have e : (fun s => if s i then f s else 0) = g := by
    funext s
    by_cases h : s i
    · have same : add i s = s := by
        funext x; apply propext; simp only [add]; grind
      simp [g,f,h,same]
    · simp [g,h]
  rw [e] at eq
  have u : massD c xs (fun s => (if pending es a s i then 1 else 0) + g s) ≤
      massD c xs f := by
    apply mono
    intro s
    by_cases h : pending es a s i
    · simp [g,f,h,h.1,hit es a s i h]
    · have le : g s ≤ f s := by rw [← e]; simp only; split <;> omega
      simpa [h] using le
  rw [plus] at u
  rw [Nat.add_mul, Nat.one_mul] at eq
  change _ ≤ c * massD c xs g
  omega

/-- Scaled expected sizes after one row split and two column splits.
m is the expected number of pairs returned from both strips. -/
theorem round (r c rows cols m first : Nat)
    (row : 4*rows ≤ r + 12*first)
    (col : 4*cols ≤ 2*c + 12*m)
    (sub : first ≤ m) :
    2*(2*rows + cols) ≤ r + c + 18*m := by omega

end
end LinearMatroid.MatchingPilot
