import LinearMatroid.DownsetReplay

/-! Squeeze a key between the two placements of the same sample. -/
namespace LinearMatroid.PairedDelay
open InversionMatch SampleCut LocalOrder DownsetReplay
variable {α β : Type}

def lo (P : α → α → Prop) (w : α → Nat) (S : Mask α) (x i : α) :=
  i ≠ x ∧ (P i x ∨ ∃ j, S j ∧ w j < w x ∧ P i j)

def hi (P : α → α → Prop) (w : α → Nat) (S : Mask α) (x i : α) :=
  i ≠ x ∧ ¬(P x i ∨ ∃ j, S j ∧ w x < w j ∧ P j i)

/-- An entire non-self bundle precedes the sampled key exactly
when assigned to that key or to a strictly earlier one. -/
theorem late {P : α → α → Prop} {w : α → Nat} {S : Mask α}
    (D : Delay P w S) (inj : ∀ i j, w i = w j → i = j)
    (x i : α) (hit : S x) :
    lo P w S x i ↔ i ≠ x ∧ D.time i ≤ w x := by
  unfold lo
  apply and_congr_right
  intro _
  constructor
  · rintro (h|h)
    · exact D.early i x h hit
    · exact Nat.le_of_lt ((D.before i x).mpr h)
  · intro h
    rcases Nat.lt_or_eq_of_le h with h|h
    · exact Or.inr ((D.before i x).mp h)
    · rcases D.source i with a|⟨j,p,_,a⟩
      · have := D.bound x; omega
      · have : j = x := inj j x (by omega)
        exact Or.inl (this ▸ p)

structure Node (α β : Type) where
  key : β → α
  rel : α → α → Prop
  w : α → Nat
  price : Order β
  known : ∀ i j, rel i j → i ≠ j → w i < w j
  blocks : ∀ i j, w (key i) < w (key j) → price.pos i < price.pos j
  reflect : ∀ i j, price.pos i < price.pos j → key i ≠ key j → w (key i) < w (key j)

variable (N : Node α β) (M : Rank β)

def bit (A : Mask α) (x : β) :=
  let D := fun z => A (N.key z) ∨ (N.key z = N.key x ∧ N.price.pos z < N.price.pos x)
  M.r D < M.r (add x D)

theorem sandwich (S : Mask α) (x : β) :
    (bit N M (hi N.rel N.w S (N.key x)) x → win M N.price x) ∧
    (win M N.price x → bit N M (lo N.rel N.w S (N.key x)) x) := by
  constructor
  · intro a
    apply Rank.smaller _ a
    intro z hz
    by_cases same : N.key z = N.key x
    · exact Or.inr ⟨same,hz⟩
    have l := N.reflect z x hz same
    refine Or.inl ⟨same, ?_⟩
    rintro (h|⟨j,_,later,h⟩)
    · exact Nat.lt_asymm l (N.known _ _ h (Ne.symm same))
    · by_cases eq : j = N.key z
      · rw [eq] at later; omega
      · have := N.known _ _ h eq; omega
  · intro a
    apply Rank.smaller _ a
    rintro z (⟨ne, h|⟨j,_,l,h⟩⟩|⟨_,h⟩)
    · exact N.blocks z x (N.known _ _ h ne)
    · apply N.blocks
      by_cases eq : N.key z = j
      · rw [eq]; exact l
      · exact Nat.lt_trans (N.known _ _ h eq) l
    · exact h

def live (S : Mask α) (i : α) :=
  ∃ x, N.key x = i ∧ bit N M (lo N.rel N.w S i) x ∧ ¬ bit N M (hi N.rel N.w S i) x

theorem own (S : Mask α) (i : α) : live N M (SampleCut.flip i S) i = live N M S i := by
  have a : lo N.rel N.w (SampleCut.flip i S) i = lo N.rel N.w S i := by
    funext z
    unfold lo SampleCut.flip
    grind
  have b : hi N.rel N.w (SampleCut.flip i S) i = hi N.rel N.w S i := by
    funext z
    unfold hi SampleCut.flip
    grind
  unfold live
  rw [a,b]

theorem half (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    mass xs (fun S => tally (fun i _ => live N M S i) xs) =
    2 * mass xs (fun S => tally (fun i _ => S i ∧ live N M S i) xs) := by
  exact twice xs full (fun S i _ => live N M S i) (fun S i _ _ => own N M S i) xs nd

end LinearMatroid.PairedDelay
