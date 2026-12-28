import LinearMatroid.CutDecoding

/-! One-sided replays of random displacement matchings. -/
namespace LinearMatroid.ReplayCuts
open ChainRange RangeUnion AnchorRounds CutDecoding Classical
noncomputable section
variable {α : Type} {p : Rel α} {a b : α → Nat} {M : Rank α}

def low (A S : Mask α) : Mask α := fun z => A z ∧ S z
def high (A S : Mask α) : Mask α := fun z => ¬A z ∨ S z

def hit (M : Rank α) (a b : α → Nat) (A S : Mask α) : Mask α :=
  fun y => A y ∧ ¬dropBit M a b (low A S) y ∧ dropBit M a b (high A S) y

/-- The two replays keep exactly the same promoted items inside A.
Every lost winner in A accounts for a unit of the cut range. -/
theorem width (early : ∀ x, b x ≤ a x)
    (ok : ∀ S, Ext p (earlier (slot M a b S)))
    (xs : List α) (A S : Mask α) (r : Nat) (budget : span M p xs A r) :
    sizeOfMask (hit M a b A S) xs ≤ r := by
  have eq : ∀ l : List α,
      sizeOfMask (hit M a b A S) l + count M (earlier (slot M a b (high A S))) A l =
      count M (earlier (slot M a b (low A S))) A l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have h := mono (M := M) early
        (show Sub (low A S) (high A S) from fun _ e => .inr e.2) x
      have back : dropBit M a b (high A S) x → win M (earlier a) x := fun e => e.1
      have dis : gain M a b x → ¬win M (earlier a) x := fun e => e.1
      have same : A x → (low A S x ↔ high A S x) := by unfold low high; grind
      simp only [count,sizeOfMask,tally] at ih ⊢
      simp only [change early (low A S) x, change early (high A S) x]
      unfold hit at *
      grind
  have := budget _ _ (ok (low A S)) (ok (high A S))
  have := eq xs
  omega

/-- Matching the restriction of the old prefix to same-side influences
is sufficient, regardless of all other coins. -/
theorem replay (A S T : Mask α) (x y : α) (out : ¬ A x) (inside : A y)
    (dep : Mask α)
    (suff : ∀ U V, (∀ z, dep z → U z → V z) →
      dropBit M a b U y → dropBit M a b V y)
    (agree : ∀ z, dep z → A z → (S z ↔ T z))
    (first : ¬dropBit M a b T y) (last : dropBit M a b (add x T) y) :
    hit M a b A S y := by
  refine ⟨inside,fun e => first (suff _ _ ?_ e),suff _ _ ?_ last⟩
  · exact fun z d h => (agree z d h.1).mp h.2
  · intro z d h
    by_cases u : A z
    · exact .inr ((agree z d u).mpr (by unfold add at h; grind))
    exact .inl u

end
end LinearMatroid.ReplayCuts
