import LinearMatroid.UnorderedPrices

/-! Deterministic core of fitting overlapping local cutoffs. -/
namespace LinearMatroid.BlockFit
open Classical PriceRegions
noncomputable section
variable {α ι : Type}

/-- No matroid or rank assumptions. Both forecasts are fitted to
the same regional counts. The training sample may be arbitrary. -/
def Within (x y e : Nat) := x ≤ y + e ∧ y ≤ x + e

theorem decoder (xs : List α) (w a b : α → Nat)
    (training : (α → Nat) → Mask α → Nat) (target : Mask α → Nat)
    (noise loss : Nat)
    (sample : ∀ c ∈ [a,b], ∀ U ∈ [region a b, region b a],
      Within (card xs (inside (classify w c) U)) (training c U) noise)
    (fit : ∀ c ∈ [a,b], ∀ U ∈ [region a b, region b a],
      Within (training c U) (target U) loss) :
    card xs (err (classify w a) (classify w b)) ≤ 4*(noise + loss) := by
  have bound (U : Mask α) (h : U ∈ [region a b, region b a]) :
      Within (card xs (inside (classify w a) U))
        (card xs (inside (classify w b) U)) (2*(noise+loss)) := by
    have u := sample a (by simp) U h
    have v := sample b (by simp) U h
    have s := fit a (by simp) U h
    have t := fit b (by simp) U h
    unfold Within at *
    omega
  have h := bound (region a b) (by simp)
  have g := bound (region b a) (by simp)
  have := accounting xs w a b
  unfold Within at *
  omega

/-- Computing training bits only requires each block's sample order. -/
theorem round (w : α → Nat) (S : Mask α) (row : ι → Mask α)
    (cut rounded : ι → Nat) (le : ∀ j, rounded j ≤ cut j)
    (last : ∀ j x, row j x → S x → w x ≤ cut j → w x ≤ rounded j) :
    ∀ x, S x → ((∀ j, row j x → w x ≤ rounded j) ↔
      (∀ j, row j x → w x ≤ cut j)) := by
  intro x hx
  exact ⟨fun h j r => Nat.le_trans (h j r) (le j),fun h j r => last j x r hx (h j r)⟩

/-- Strict price regions are winners of a single minimum contest
on two copies of every row. Resolve ties towards the first copy. -/
theorem colour (a b : α → Nat) (side : α → Bool)
    (value : α → Nat) (low : ∀ x, value x ≤ a x ∧ value x ≤ b x)
    (attain : ∀ x, value x = if side x then b x else a x)
    (tie : ∀ x, a x = b x → side x = false) :
    ∀ x, region a b x ↔ side x = true := by
  intro x
  have := low x
  have := attain x
  have := tie x
  unfold region
  grind

/-- A short tight row with a missing bit can be pushed into violation
by a single addition. This is the multiplicity charge in the endpoint bound. -/
theorem push (xs : List α) (i : α) (nd : xs.Nodup) (hi : i ∈ xs)
    (A : Mask α) (out : ¬A i) :
    card xs (fun x => A x ∨ x = i) = card xs A + 1 := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons] at nd hi
    by_cases eq : x = i
    · subst x
      have h : xs.filter (fun x => decide (A x ∨ x = i)) =
          xs.filter (fun x => decide (A x)) := by
        apply List.filter_congr
        intro y hy
        have n : y ≠ i := by grind
        simp [n]
      simp [card,out] at h ⊢
      rw [h]
    · specialize ih nd.2 (by grind)
      by_cases hx : A x <;> simp [card,eq,hx] at * <;> omega

end
end LinearMatroid.BlockFit
