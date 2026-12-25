import Std

namespace LinearMatroid.HalfGroups

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega

variable {I V : Type}

private theorem ordered (a b : I → V) (rank : V → Nat) (rows : List I)
    (best : ∀ i ∈ rows, a i ≠ b i → rank (a i) < rank (b i)) :
    ((rows.map a).map rank).sum ≤ ((rows.map b).map rank).sum ∧
    (((rows.map a).map rank).sum = ((rows.map b).map rank).sum →
      rows.map a = rows.map b) := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨le,eq⟩ := ih (fun j h => best j (by simp [h]))
    have h := best i (by simp)
    simp only [List.map_cons, List.sum_cons]
    by_cases e : a i = b i
    · rw [e]
      exact ⟨by omega, fun u => by rw [eq (by omega)]⟩
    · have := h e
      exact ⟨by omega, fun u => by omega⟩

/-- The decoder need only recover the occurrence count of each label.
Even an arbitrary feasible reassignment with these counts is forced. -/
theorem extrema (rows : List I) (sets : I → V → Prop) (a b : I → V)
    (rank : V → Nat)
    (best : ∀ i ∈ rows, ∀ y, sets i y → a i ≠ y → rank (a i) < rank y)
    (valid : ∀ i ∈ rows, sets i (b i))
    (counts : (rows.map a).Perm (rows.map b)) :
    rows.map a = rows.map b :=
  (ordered a b rank rows (fun i h => best i h _ (valid i h))).2
    (permSum (counts.map rank))

theorem capacity (w anchors targets heads : Nat) (large : 16 ≤ w)
    (ha : anchors ≤ w/16) (ht : targets ≤ w/16) (hh : heads ≤ targets) :
    w ≤ 32*(w/16) ∧ anchors + targets + heads ≤ w/2 := by omega

/-- Scaled expectations. pay includes the O(n) message overhead for
each decoder and the first stage plus all exceptional charges. -/
theorem absorb (A pay W₁ W₂ V₁ V₂ : Nat)
    (stages : A ≤ pay + 65536*(W₁+W₂))
    (large : W₁ ≤ 1536*V₁) (small : W₂ ≤ 1395*V₂)
    (code₁ : 2^48 * V₁ ≤ 2 * (2^48 * pay + 16*A))
    (code₂ : 63*2^48 * V₂ ≤ 128 * (2^48 * pay + 16*A)) :
    A ≤ 2^30 * pay := by omega

end LinearMatroid.HalfGroups
