import LinearMatroid.SealForest

/-! Only joins paid for by terminal components need depth fields. -/
namespace LinearMatroid.TerminalDates
open SealForest

theorem budget (closed terminal : Nat) :
    closed + terminal - 1 = (closed - 1) + (closed + terminal - 1 - (closed - 1)) ∧
    closed + terminal - 1 - (closed - 1) ≤ terminal := by omega

variable {α : Type}

/-- Subtract the independently specified local and dated endpoint multisets
from two possible parent degree realisations. -/
theorem strip {a b l l' d d' : List α} (p : (a ++ l ++ d).Perm (b ++ l' ++ d'))
    (localIDs : l.Perm l') (dates : d.Perm d') : a.Perm b := by
  have h := p.trans (((List.Perm.refl b).append localIDs.symm).append dates.symm)
  exact (List.perm_append_right_iff _).mp ((List.perm_append_right_iff _).mp h)

theorem recover [DecidableEq α] (block : α → Nat) (V : List α) (nd : V.Nodup)
    (E F : List (α × α))
    (endsE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (endsF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (l r d g : List α)
    (left : (F.map Prod.fst ++ l ++ d).Perm (E.map Prod.fst ++ l ++ d))
    (right : (F.map Prod.snd ++ r ++ g).Perm (E.map Prod.snd ++ r ++ g))
    (acyclicE : Acyclic E)
    (spans : ∀ x ∈ V, ∀ y ∈ V, block x = block y → Reach E x y)
    (acyclicF : Acyclic F) :
    ∀ x ∈ V, ∀ y ∈ V, (Reach F x y ↔ block x = block y) :=
  blocks_recovered block V nd E F endsE endsF internal ordered
    (strip left (.refl _) (.refl _)) (strip right (.refl _) (.refl _))
    acyclicE spans acyclicF

/-- The spine clock bounds any admissible separator. An attached pair
whose two times are on the same side of this window has forced status. -/
theorem forced (lo hi cutoff winner loser : Nat) (inside : Prop)
    (window : lo ≤ cutoff ∧ cutoff < hi)
    (admit : inside → winner ≤ cutoff)
    (cross : ¬ inside → cutoff < loser)
    (timing : loser < lo ∨ hi < winner) :
    inside ↔ loser < lo := by
  by_cases h : inside
  · have := admit h
    exact ⟨fun _ => by omega, fun _ => h⟩
  · have := cross h
    exact ⟨fun b => (h b).elim, fun _ => by omega⟩

/-- Distinct assignments cannot give the same decisions at all the
levels the two paths have in common. Depths start at zero. -/
theorem unique (a b : Nat)
    (agree : ∀ j, j ≤ a → j ≤ b → (j < a ↔ j < b)) : a = b := by
  have := agree (min a b) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  omega

end LinearMatroid.TerminalDates
