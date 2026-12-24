import LinearMatroid.LocalOrder

/-! Endpoint compression for a time interval and weak ordering of batched exits. -/
namespace LinearMatroid.ReleaseBatch
open LocalOrder
variable {α : Type}

/-- P consists of old labels. The actual conditioning set Q for a
particular query includes the cheaper old labels and a subset of the
interval's variables. -/
theorem sandwich (M : Rank α) (P Q : Mask α) (x : α) (t : List α)
    (hx : P x) (lo : Sub (seen P t) Q)
    (hi : Sub Q (pool (fun y => ¬ P y) P t)) :
    (lower M P x t → M.r Q < M.r (add x Q)) ∧
    (M.r Q < M.r (add x Q) → upper M P x t) :=
  ⟨fun h => Rank.smaller hi h.2, fun h => ⟨hx, Rank.smaller lo h⟩⟩

theorem compressed (M : Rank α) (P : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (b : Nat)
    (nb : M.r (fun x => ¬ P x) ≤ b) (mono : M.r P ≤ M.r allItems) :
    tally (fun x t => upper M P x t ∧ ¬ lower M P x t) xs + b ≤ 2*b := by
  have h := width M P xs full
  dsimp only at h
  omega

/-- The selected sets at batch boundaries only give a weak order. -/
theorem lastOrder (selected : Nat → α → Prop) (w last : α → Nat)
    (x y : α) (hx : selected (last x) x)
    (finished : ∀ t, selected t y → t ≤ last y)
    (downward : ∀ t, selected t x → w y < w x → selected t y)
    (dearer : w y < w x) : last x ≤ last y :=
  finished _ (downward _ hx dearer)

/-- A group of labels sharing a last checkpoint is contained in the
union of the elementary losses during the next batch. -/
theorem losses (sets : Nat → Mask α) (start b : Nat) (x : α)
    (h : sets start x) (out : ¬ sets (start+b) x) :
    ∃ i, start ≤ i ∧ i < start+b ∧ sets i x ∧ ¬ sets (i+1) x := by
  induction b with
  | zero => exact False.elim (out h)
  | succ b ih =>
    by_cases s : sets (start+b) x
    · exact ⟨start+b, by omega, by omega, s, out⟩
    obtain ⟨i,a,c,d,e⟩ := ih s
    exact ⟨i,a,by omega,d,e⟩

end LinearMatroid.ReleaseBatch
