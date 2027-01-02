import LinearMatroid.LocalOrder

/-! Lifted failures cost one unit of rank lost on the external
coordinates. Lists are cheapest first, so the tail is dearer. -/
namespace LinearMatroid.ScreenDefect
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- The remainder of the lifted circuit lies in the fixed pool,
the common coordinates being contracted, or the dearer outside tail.
The key coordinates in the circuit are dearer than the rejected row. -/
theorem lift (M : Rank α) (price : α → Nat)
    (W P Z common R : Mask α) (y w : α) (tail : List α)
    (rejected : W w)
    (support : ∀ x, R x → W x ∨ P x ∨ Z x ∨ common x)
    (coordinate : ∀ x, R x → P x → price w < price x)
    (minimum : ∀ x, R x → Z x → price y < price x)
    (later : ∀ x, Z x → price y < price x → x ∈ tail)
    (circuit : M.r (add y R) ≤ M.r R) :
    ¬ pick M (fun x => common x ∨ W x ∨
      (P x ∧ ∃ z, W z ∧ price z < price x)) Z y tail := by
  intro win
  apply Nat.not_lt_of_ge circuit
  refine Rank.smaller ?_ win.2
  intro x hx
  rcases support x hx with h|h|h|h
  · exact Or.inl (.inr (.inl h))
  · exact Or.inl (.inr (.inr ⟨h,w,rejected,coordinate x hx h⟩))
  · exact Or.inr ⟨later _ h (minimum x hx h),h⟩
  · exact Or.inl (.inl h)

/-- The test may have omitted some key coordinates. A coordinate
outside the test that touches a supporting witness is inactive
there, since both of its active keys were included. -/
theorem omitted (price : α → Nat) (included : α → Prop)
    (w x a : α) (dearer : price w ≤ price a)
    (outside : ¬ included x)
    (keys : price x < price a → included x)
    (strict : price x ≠ price a) : price w < price x := by
  have := mt keys outside
  omega

/-- F counts distinct failed coordinates from any collection of lifts,
even if they come from different projected bases. -/
theorem charge (M : Rank α) (L Z F : Mask α) (xs : List α)
    (fail : ∀ x t, x :: t <:+ xs → F x → Z x ∧ ¬ pick M L Z x t) :
    sizeOfMask F xs + M.r (pool L Z xs) ≤ sizeOfMask Z xs + M.r L := by
  have bound : sizeOfMask F xs + tally (pick M L Z) xs ≤ sizeOfMask Z xs := by
    induction xs with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have h := fail x t (List.suffix_refl _)
      specialize ih (fun a s suf => fail a s (suf.trans (List.suffix_cons _ _)))
      have pos : pick M L Z x t → Z x := And.left
      simp only [sizeOfMask,tally] at *
      grind
  have := total M L Z xs
  omega
/-- At the price of y, expose only dearer rows. Delay each coordinate
of P until the first cheaper row appears. -/
def available (price : α → Nat) (W P common : Mask α) (y x : α) : Prop :=
  common x ∨ (W x ∧ price y < price x) ∨
    (P x ∧ ∃ z, W z ∧ price y < price z ∧ price z < price x)

theorem filtered (M : Rank α) (price : α → Nat)
    (W P Z common R : Mask α) (y w : α) (tail : List α)
    (rejected : W w) (cheaper : price y < price w)
    (support : ∀ x, R x → W x ∨ P x ∨ Z x ∨ common x)
    (coordinate : ∀ x, R x → P x → price w < price x)
    (minimum : ∀ x, R x → price y < price x)
    (later : ∀ x, Z x → price y < price x → x ∈ tail)
    (circuit : M.r (add y R) ≤ M.r R) :
    ¬ pick M (available price W P common y) Z y tail := by
  intro win
  apply Nat.not_lt_of_ge circuit
  refine Rank.smaller ?_ win.2
  intro x hx
  rcases support x hx with h|h|h|h
  · exact Or.inl (.inr (.inl ⟨h, minimum x hx⟩))
  · exact Or.inl (.inr (.inr ⟨h,w,rejected,cheaper,coordinate x hx h⟩))
  · exact Or.inr ⟨later _ h (minimum x hx),h⟩
  · exact Or.inl (.inl h)

/-- Even with a different pool at each position, the filtered count
is bounded by the static rank loss. -/
theorem sandwich (M : Rank α) (L Z F : Mask α) (A : α → Mask α) (xs : List α)
    (subset : ∀ y, Sub (A y) L)
    (fail : ∀ x t, x :: t <:+ xs → F x → Z x ∧ ¬ pick M (A x) Z x t) :
    let misses := tally (fun x t => Z x ∧ ¬ pick M (A x) Z x t) xs
    sizeOfMask F xs ≤ misses ∧
    misses + M.r (pool L Z xs) ≤ sizeOfMask Z xs + M.r L := by
  have bound : sizeOfMask F xs ≤ tally (fun x t => Z x ∧ ¬ pick M (A x) Z x t) xs ∧
      tally (fun x t => Z x ∧ ¬ pick M (A x) Z x t) xs +
        tally (pick M L Z) xs ≤ sizeOfMask Z xs := by
    induction xs with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have h := fail x t (List.suffix_refl _)
      specialize ih (fun a s suf => fail a s (suf.trans (List.suffix_cons _ _)))
      have pos : pick M L Z x t → Z x := And.left
      have keep : pick M L Z x t → pick M (A x) Z x t := by
        intro h
        refine ⟨h.1, Rank.smaller ?_ h.2⟩
        exact fun z hz => Or.imp (subset x z) id hz
      simp only [sizeOfMask,tally] at *
      grind
  exact ⟨bound.1, by have := total M L Z xs; omega⟩

end
end LinearMatroid.ScreenDefect
