import LinearMatroid.LocalOrder
import LinearMatroid.Posterior

namespace LinearMatroid.PivotEscape

variable {α : Type}

def rises (M : Rank α) (x : α) (P : Mask α) := M.r P < M.r (add x P)

/-- A label still forced after deleting the unknown positions.
Here hi is the full bucket upper bound on the predecessor set. -/
theorem deleted (M : Rank α) (x : α) (live hi : Mask α)
    (h : rises M x hi) : rises M x (fun y => live y ∧ hi y) :=
  Rank.smaller (fun _ hy => hy.2) h

/-- The other direction pessimistically puts all unknowns first. -/
theorem contracted (M : Rank α) (x : α) (live lo : Mask α)
    (h : ¬ rises M x lo) : ¬ rises M x (fun y => ¬live y ∨ lo y) :=
  fun t => h (Rank.smaller (fun _ hy => Or.inr hy) t)

/-- Both optimistic reports can err only in the same ambiguity set.
Use either report on ties. -/
theorem badReport (M : Rank α) (x : α) (live lo hi : Mask α) (tail : List α)
    (hx : live x) (below : ∀ y, lo y → y ∈ tail) (above : ∀ y ∈ tail, hi y)
    (win : Prop) (yes : win → rises M x (fun y => live y ∧ hi y))
    (no : ¬win → ¬ rises M x (fun y => ¬live y ∨ lo y))
    (err : ¬ (win ↔ takeItem M allItems x tail)) :
    LocalOrder.upper M live x tail ∧ ¬ LocalOrder.lower M live x tail := by
  obtain ⟨l,r⟩ := LocalOrder.sandwich M live x tail hx
  by_cases h : win
  · refine ⟨⟨hx, Rank.smaller ?_ (yes h)⟩, fun t => err ⟨fun _ => l t,fun _ => h⟩⟩
    exact fun y hy => ⟨hy.2, above y hy.1⟩
  · have t : takeItem M allItems x tail :=
      Classical.byContradiction fun f => err ⟨fun w => (h w).elim,fun w => (f w).elim⟩
    refine ⟨r t, fun u => no h (Rank.smaller ?_ u.2)⟩
    intro y hy
    by_cases a : live y
    · exact Or.inr ⟨below y (hy.resolve_left (not_not_intro a)),a⟩
    · exact Or.inl a

/-- Conditional variance telescoping. Use zero for a frozen label.
Comparing the end to the original posterior costs the total spill. -/
theorem endBudget (initial final original gain errors removed : Rat)
    (drift : final + gain ≤ initial + errors)
    (diff : original ≤ final + errors + removed)
    (pos : 0 ≤ removed) (small : 128 * errors ≤ removed) :
    gain ≤ (initial - original) + 2 * removed := by grind

/-- The constants in the three inequalities can all be enlarged to K.
C is total expected comparisons, n includes preliminary work. -/
theorem absorb (C n U G a b K : Rat)
    (hb : 0 ≤ b) (hk : 1 ≤ K) (hc : 0 ≤ C)
    (price : U + G ≤ K * a * C)
    (bill : C ≤ K * (n + b * (U + G)))
    (width : 2 * K * K * b * a ≤ 1) :
    C ≤ 2 * K * n := by
  have := Rat.mul_le_mul_of_nonneg_left price (Rat.mul_nonneg (show 0 ≤ K by grind) hb)
  have := Rat.mul_le_mul_of_nonneg_right width hc
  grind

theorem escape (touched skipped reports wrong C a : Rat)
    (cover : touched ≤ skipped + reports)
    (sound : wrong ≤ skipped)
    (price : 12 * reports ≤ a * C + 144 * wrong) :
    12 * touched ≤ a * C + 156 * skipped := by grind

/-- Greedily cover the most remaining intervals. For a fixed rival
its final uncovered load is at most each increment along the way. -/
theorem residual (k : Nat) (mass : Nat → Rat) (load : Rat)
    (start : mass 0 = 0)
    (step : ∀ i, i < k → mass i + load ≤ mass (i+1)) :
    (k : Rat) * load ≤ mass k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    specialize ih (fun i h => step i (by omega))
    have := step k (by omega)
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

end LinearMatroid.PivotEscape
