import LinearMatroid.BatchRebuild

/-! A compressed failure batch can be contracted in place of the entire
batch if it covers the failures without the discarded sample seeds. -/
namespace LinearMatroid.BatchCompression
open LocalTimes PairCert PrefixRebuild
variable {α : Type} {M : Rank α} {lt : α → α → Prop}
variable {C T V H L Z : Mask α}

theorem killed (compressed : covers M lt C T Z L) :
    Sub (winners M lt (fun z => C z ∨ Z z) T (fun z => V z ∧ ¬ Z z))
      (fun z => winners M lt C T V z ∧ ¬ L z) := by
  intro x h
  refine ⟨(BatchRebuild.remain x h).1, fun hx => h.2 ?_⟩
  intro inc
  apply compressed x hx
  apply Rank.smaller _ inc
  simp only [Sub, floorSet]
  grind

theorem progress (E : Ground α) (compressed : covers M lt C T Z L) :
    card E (fun z => winners M lt C T V z ∧ L z) +
    card E (winners M lt (fun z => C z ∨ Z z) T (fun z => V z ∧ ¬ Z z))
    ≤ card E (winners M lt C T V) := by
  unfold card
  exact Nat.le_trans (Nat.add_le_add_left (CircuitQuota.mono (killed compressed) E.xs) _)
    (Nat.le_of_eq (BatchRebuild.partition _ _ E.xs))

theorem stop (old : covers M lt C T H (fun z => V z ∧ ¬ L z))
    (compressed : covers M lt C T Z L) :
    covers M lt C T (fun z => H z ∨ Z z) V := by
  intro x v inc
  by_cases h : L x
  · apply compressed x h
    apply Rank.smaller _ inc
    simp only [Sub, floorSet]
    grind
  apply old x ⟨v,h⟩
  apply Rank.smaller _ inc
  simp only [Sub, floorSet]
  grind

/-- A linear envelope for the expected number of records. Each of
the first k dyadic blocks costs at most r. Later positions cost
at most 1/s each when their index is at least s*r. -/
theorem envelope (size r early late s k : Nat)
    (blocks : early ≤ k*r) (tail : s*late ≤ size) :
    s*(early+late) ≤ s*(k*r)+size := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left s blocks) tail

end LinearMatroid.BatchCompression
