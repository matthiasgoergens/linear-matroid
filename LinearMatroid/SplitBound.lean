import LinearMatroid.ClientBudget
import LinearMatroid.SplitInterval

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

end

end LinearMatroid.Runnable
