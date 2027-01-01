import LinearMatroid.TargetPivot

/-! Obstruction to extrema in a block of clones. -/
namespace LinearMatroid.CloneForecast
open Freeze SlotColumns
variable {α : Type}
open Classical

noncomputable def num (s : Mask α) (xs : List α) := (xs.filter (fun x => decide (s x))).length

theorem charge (s t u : Mask α) (xs : List α)
    (h : ∀ x, s x → t x ∨ u x) : num s xs ≤ num t xs + num u xs := by
  unfold num
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := h x
    simp only [List.filter_cons]
    split <;> split <;> split <;> simp_all <;> grind

/-- H is the current basis minus one row. If the reported minimum y
is deep inside the block, cheaper tail witnesses must belong to H
by clone symmetry. One was already selected by the forecast. Its
predecessors then force H to span y via the earlier blocks. -/
theorem obstruct (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (H earlier block initial tail front : Mask α) (y : α) (r : Nat)
    (prior : Spans M H earlier)
    (uniform : ∀ S : Mask α, (∀ x, S x → block x) → r ≤ num S xs →
      Closed M (fun x => earlier x ∨ S x) y)
    (cheap : Spans M H tail)
    (clones : ∀ z, tail z → ¬H z → Closed M H z → Closed M H y)
    (pref : ∀ z, tail z → initial z → ∀ x, front x → initial x)
    (inBlock : ∀ x, front x → block x)
    (added : num (fun x => H x ∧ ¬initial x) xs < num tail xs)
    (kept : r + num (fun x => initial x ∧ ¬H x) xs ≤ num front xs) :
    Closed M H y := by
  apply Classical.byContradiction
  intro out
  have witness : ∃ z, tail z ∧ initial z := by
    apply Classical.byContradiction
    intro none
    have le := charge tail (fun x => H x ∧ ¬initial x) (fun _ => False) xs (by
      intro z hz
      exact Or.inl ⟨Classical.byContradiction (fun a => out (clones z hz a (cheap z hz))),
        fun a => none ⟨z,hz,a⟩⟩)
    have zero : num (fun _ : α => False) xs = 0 := by simp [num]
    omega
  obtain ⟨z,hz,init⟩ := witness
  let S : Mask α := fun x => front x ∧ H x
  have le := charge front S (fun x => initial x ∧ ¬H x) xs (by
    intro x hx
    by_cases a : H x
    · exact Or.inl ⟨hx,a⟩
    · exact Or.inr ⟨pref z hz init x hx,a⟩)
  apply out
  apply through M xs full (D := fun x => earlier x ∨ S x)
  · intro x hx
    rcases hx with a | a
    · exact prior x a
    · exact TargetPivot.closedMem M a.2
  exact uniform S (fun x h => inBlock x h.1) (by omega)

end LinearMatroid.CloneForecast
