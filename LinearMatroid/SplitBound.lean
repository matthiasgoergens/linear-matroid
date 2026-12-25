import LinearMatroid.SplitSort
import LinearMatroid.SplitInterval
import LinearMatroid.SplitTree

/-!
The simulator of `SplitRun.lean` follows the machine of `Discount.lean`.

`refine_spec`: an uncached request, run with real comparisons, is one
`Discount.step` for the actual words, costs at most three comparisons,
and leaves a longer cache that is still a prefix of the actual word.
-/
namespace LinearMatroid.Runnable

open Discount

/-! ### Lists -/

theorem prefix_getD {p l : List Bool} (h : p <+: l) (d : Nat) (hd : d < p.length) (a : Bool) :
    l.getD d a = p.getD d a := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD, List.getElem?_append_left hd]

theorem prefix_snoc {p l : List Bool} (h : p <+: l) (hl : p.length < l.length) (a : Bool) :
    p ++ [l.getD p.length a] <+: l := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hl
  | cons b t => exact ⟨t, by simp [List.getD]⟩

theorem bits_snoc (v : List Bool) (b : Bool) :
    bitsValue (v ++ [b]) = 2 * bitsValue v + (if b then 1 else 0) := by
  simp [bitsValue, List.foldl_append]

theorem mid_arith (bv P r : Nat) (iv : bv * (P * 2) ≤ r ∧ r < bv * (P * 2) + P * 2) :
    (2 * bv + (if decide (bv * (P * 2) + P ≤ r) = true then 1 else 0)) * P ≤ r ∧
    r < (2 * bv + (if decide (bv * (P * 2) + P ≤ r) = true then 1 else 0)) * P + P := by
  rw [bits_step]
  by_cases m : bv * (P * 2) + P ≤ r
  · simp [m] <;> omega
  · simp [m] <;> omega

/-! ### Comparisons with anchors -/

section
variable (anchors : List Nat) (lt : Nat → Nat → Bool)

theorem atLeast_cost (x j : Nat) : (atLeast anchors x j).cost lt ≤ 1 := by
  unfold atLeast
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · simp [cost_bind, cost_less, cost_pure]

variable (rank : Nat → Nat)
  (hat : ∀ x j, (atLeast anchors x j).val lt = decide (j ≤ rank x))

include hat in
theorem hitTest_val (x low hi : Nat) :
    (hitTest anchors x low hi).val lt = decide (low ≤ rank x ∧ rank x < hi) := by
  unfold hitTest
  rw [val_bind, hat]
  by_cases a : low ≤ rank x
  · by_cases b : hi ≤ rank x
    · have nb : ¬ rank x < hi := by omega
      simp [a, b, nb, val_bind, hat, val_pure]
    · have nb : rank x < hi := by omega
      simp [a, b, nb, val_bind, hat, val_pure]
  · simp [a, val_pure]

theorem hitTest_cost (x low hi : Nat) : (hitTest anchors x low hi).cost lt ≤ 2 := by
  unfold hitTest
  rw [cost_bind]
  have a := atLeast_cost anchors lt x low
  split
  · rw [cost_bind, cost_pure]
    have b := atLeast_cost anchors lt x hi
    omega
  · rw [cost_pure]
    omega

/-! ### One uncached request -/

variable (ts : List Cand) (H : Nat) (R : Nat → List Bool)
  (hR : ∀ x, R x = wordBits (rank x) H) (hrank : ∀ x, rank x < 2 ^ H)

include hat hR hrank in
theorem refine_spec (s : Sim) (x : Nat)
    (short : ∀ c ∈ ts, (c.word x).length ≤ H)
    (cont : ∀ c ∈ ts, 0 < s.st.wt c → Strict (s.st.cache x) (c.word x))
    (pos : 0 < tot s.st.wt ts)
    (hv : s.st.cache x <+: R x) (hlen : (s.st.cache x).length < H) :
    (∃ b, ((refine ts anchors H s x).val lt).st = step ts Cand.word R H s.st x b) ∧
    ((refine ts anchors H s x).val lt).answered = s.answered ∧
    ((refine ts anchors H s x).val lt).st.cache x <+: R x ∧
    (s.st.cache x).length < (((refine ts anchors H s x).val lt).st.cache x).length ∧
    (∀ y, y ≠ x → ((refine ts anchors H s x).val lt).st.cache y = s.st.cache y) ∧
    (refine ts anchors H s x).cost lt ≤ 3 := by
  obtain ⟨t1, t2, t3⟩ := target_spec ts Cand.word H s.st x short cont pos (by omega)
  have iq := interval H (rank x) _ (hrank x) t3
  rw [← hR] at iq
  have costT := hitTest_cost anchors lt x
    (bitsValue (target ts Cand.word H s.st x) * 2 ^ (H - (target ts Cand.word H s.st x).length))
    (bitsValue (target ts Cand.word H s.st x) * 2 ^ (H - (target ts Cand.word H s.st x).length)
      + 2 ^ (H - (target ts Cand.word H s.st x).length))
  by_cases hit : target ts Cand.word H s.st x <+: R x
  · have hv' := iq.mp hit
    have val : (refine ts anchors H s x).val lt
        = { s with st := stepWith ts Cand.word H true s.st x false } := by
      unfold refine
      rw [val_bind, hitTest_val anchors lt rank hat]
      simp [hv', val_pure]
    have cost : (refine ts anchors H s x).cost lt ≤ 3 := by
      unfold refine
      rw [cost_bind, hitTest_val anchors lt rank hat]
      simp only [hv', and_self, decide_true, ↓reduceIte, cost_pure]
      omega
    rw [val]
    refine ⟨⟨false, ?_⟩, rfl, ?_, ?_, ?_, cost⟩
    · rw [step_eq]
      simp [hit]
    · simp [stepWith, setAt, hit]
    · simp only [stepWith, setAt, ↓reduceIte]
      exact t2
    · intro y hy
      simp [stepWith, setAt, hy]
  · have hv' : ¬ (bitsValue (target ts Cand.word H s.st x)
          * 2 ^ (H - (target ts Cand.word H s.st x).length) ≤ rank x ∧
        rank x < bitsValue (target ts Cand.word H s.st x)
          * 2 ^ (H - (target ts Cand.word H s.st x).length)
          + 2 ^ (H - (target ts Cand.word H s.st x).length)) := fun c => hit (iq.mpr c)
    have val : (refine ts anchors H s x).val lt
        = { s with st := (stepWith ts Cand.word H false s.st x
              (decide (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
                + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x))) } := by
      unfold refine
      rw [val_bind, hitTest_val anchors lt rank hat]
      simp [hv', val_bind, val_pure, hat]
    have cost : (refine ts anchors H s x).cost lt ≤ 3 := by
      unfold refine
      rw [cost_bind, hitTest_val anchors lt rank hat]
      have a := atLeast_cost anchors lt x (bitsValue (s.st.cache x)
        * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1))
      simp only [hv', decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, cost_pure]
      omega
    rw [val]
    refine ⟨⟨decide (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
                + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x), ?_⟩, rfl, ?_, ?_, ?_, cost⟩
    · rw [step_eq]
      simp [hit]
    · -- the bought bit is the next bit of the actual word
      have iv := (interval H (rank x) (s.st.cache x) (hrank x) (by omega)).mp (by rw [← hR]; exact hv)
      have pe : 2 ^ (H - (s.st.cache x).length) = 2 ^ (H - (s.st.cache x).length - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [pe] at iv
      have goal := (interval H (rank x) (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)])
        (hrank x) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).mpr
      simp only [stepWith, setAt, ↓reduceIte, Bool.false_eq_true]
      rw [hR]
      apply goal
      have l : H - (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)]).length
          = H - (s.st.cache x).length - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [l, bits_snoc, pe]
      exact mid_arith _ _ _ iv
    · simp [stepWith, setAt]
    · intro y hy
      simp [stepWith, setAt, hy]

end

end LinearMatroid.Runnable
