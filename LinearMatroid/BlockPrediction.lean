import LinearMatroid.Freeze

/-! Bound actual missed winners by a scan of whole blocks. S is the
real prefix and D the union of blocks already opened. A block opens
just before its first unpredicted label. -/
namespace LinearMatroid.BlockPrediction
open Classical Freeze
noncomputable section
variable {α : Type}

inductive Run (M : Rank α) : Mask α → Mask α → Nat → Nat → Prop where
  | start : Run M (fun _ => False) (fun _ => False) 0 0
  | predicted {S D k c} (x : α) : Run M S D k c → Run M (add x S) D k c
  | outside {S D k c} (x : α) : Run M S D k c → D x →
      Run M (add x S) D (k + (M.r (add x S) - M.r S)) c
  | unlock {S D k c} (A B : Mask α) : Run M S D k c → Sub A S →
      Run M S (join (join D A) B) k (c + gain M D A B)

/-- The potential counts the extra rank already released by the
whole-block scan. No requirement to preserve within-block sorting. -/
theorem potential (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {S D : Mask α} {k c : Nat} (run : Run M S D k c) :
    k + M.r (join S D) ≤ c + M.r S := by
  induction run with
  | start =>
    rw [show join (fun _ : α => False) (fun _ => False) = (fun _ => False) by
      funext x; simp [join]]; omega
  | @predicted S D k c x _ ih =>
    have h := M.diminish x S (join S D) (fun _ a => .inl a)
    rw [show join (add x S) D = add x (join S D) by funext y; simp [join,add,or_assoc]]
    omega
  | @outside S D k c x _ d ih =>
    have := (M.step x S).1
    rw [show join (add x S) D = join S D by
      funext y; simp only [join,add]; grind]
    omega
  | @unlock S D k c A B _ h ih =>
    have inc : Sub (join D A) (join S D) := by
      rintro x (a|a)
      · exact .inr a
      · exact .inl (h x a)
    have u := dr M xs full inc B
    rw [show join S (join (join D A) B) = join (join S D) B by
      funext y; have := h y; simp only [join]; grind]
    unfold gain
    omega

theorem missed (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {D : Mask α} {k c : Nat} (run : Run M (fun _ => True) D k c) : k ≤ c := by
  have u := potential M xs full run
  rw [show join (fun _ => True) D = (fun _ => True) by funext y; simp [join]] at u
  omega

end
end LinearMatroid.BlockPrediction
