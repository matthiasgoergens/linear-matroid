import LinearMatroid.SplitSort

/-!
Comparisons with sorted anchors answer rank questions.

`anchorRank w anchors x` is the number of anchors at or before `x`.
For anchors sorted by weight, `atLeast anchors x j` returns
`j ≤ anchorRank w anchors x`, and the rank fits in `heightOf` bits.
-/
namespace LinearMatroid.Runnable

/-- The number of anchors at or before `x`. -/
def anchorRank (w : Nat → Nat) (anchors : List Nat) (x : Nat) : Nat :=
  (anchors.filter (fun a => decide (w a ≤ w x))).length

theorem sorted_index (w : Nat → Nat) (t : Nat) :
    ∀ (l : List Nat), l.Pairwise (fun a b => w a ≤ w b) → ∀ i, i < l.length →
      (w (l.getD i 0) ≤ t ↔ i < (l.filter (fun a => decide (w a ≤ t))).length) := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons a l ih =>
    intro sorted i hi
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    by_cases pa : w a ≤ t
    · cases i with
      | zero => simp [pa]
      | succ i =>
        have := ih rest i (by simpa using hi)
        simp only [List.getD_cons_succ, List.filter_cons, pa, decide_true, ↓reduceIte,
          List.length_cons]
        omega
    · have none : l.filter (fun b => decide (w b ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have := first b hb
        simp only [decide_eq_true_eq]
        omega
      have big : ¬ w ((a :: l).getD i 0) ≤ t := by
        cases i with
        | zero => simpa using pa
        | succ i =>
          have hi' : i < l.length := by simpa using hi
          have mem : l.getD i 0 ∈ l := by
            simp [List.getD, hi']
          have := first _ mem
          simp only [List.getD_cons_succ]
          omega
      simp only [List.filter_cons, pa, decide_false, Bool.false_eq_true, ↓reduceIte, none,
        List.length_nil]
      constructor
      · intro h; exact absurd h big
      · intro h; omega

theorem atLeast_val (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y)) (anchors : List Nat)
    (sorted : anchors.Pairwise (fun a b => w a ≤ w b)) (x j : Nat) :
    (atLeast anchors x j).val lt = decide (j ≤ anchorRank w anchors x) := by
  unfold atLeast
  by_cases z : j = 0
  · subst z
    simp [val_pure]
  · have le : anchorRank w anchors x ≤ anchors.length := List.length_filter_le _ _
    by_cases far : anchors.length < j
    · have : ¬ j ≤ anchorRank w anchors x := by omega
      simp [z, far, this, val_pure]
    · have idx := sorted_index w (w x) anchors sorted (j - 1) (by omega)
      have e : (j ≤ anchorRank w anchors x) ↔ w (anchors.getD (j - 1) 0) ≤ w x := by
        rw [idx]
        unfold anchorRank
        omega
      clear idx
      generalize anchors.getD (j - 1) 0 = a at e ⊢
      simp only [beq_iff_eq, z, ↓reduceIte, far, val_bind, val_less, val_pure, ord]
      by_cases c : w a ≤ w x
      · have n : ¬ w x < w a := by omega
        simp [e, c, n]
      · have n : w x < w a := by omega
        simp [e, c, n]

theorem heightOf_spec (k : Nat) : k + 1 ≤ 2 ^ heightOf k := by
  unfold heightOf
  cases h : (List.range (k + 2)).find? (fun h => decide (k + 1 ≤ 2 ^ h)) with
  | some a =>
    have := List.find?_some h
    simpa using this
  | none =>
    have all := List.find?_eq_none.mp h (k + 1) (by simp)
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    simp at all
    omega

theorem anchorRank_lt (w : Nat → Nat) (anchors : List Nat) (x : Nat) :
    anchorRank w anchors x < 2 ^ heightOf anchors.length := by
  have le : anchorRank w anchors x ≤ anchors.length := List.length_filter_le _ _
  have := heightOf_spec anchors.length
  omega

theorem wordBits_length (H : Nat) : ∀ v, (wordBits v H).length = H := by
  induction H with
  | zero => intro v; rfl
  | succ H ih =>
    intro v
    simp only [wordBits]
    split <;> simp [ih]

end LinearMatroid.Runnable
