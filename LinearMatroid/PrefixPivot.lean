import LinearMatroid.ParallelSpan

/-! Test a batch after different contractions in the two projections.
Measure distance by the rank of their union over a single contraction. -/
namespace LinearMatroid.PrefixPivot
open Classical Freeze HiddenHierarchy LocalOrder MarkSpan
noncomputable section
variable {α β γ : Type} {A B R : Rank α} {E C : Mask α}

def errors (A B : Rank α) (E C : Mask α) (l : List α) :=
  tally (fun x t => ¬ (pick A E allItems x t ↔ pick B C allItems x t)) l

theorem triangle (A B : Rank α) (E C : Mask α) (l : List α) :
    errors A B E C l ≤ BatchSpan.errors A B E l + errors B B E C l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [errors,BatchSpan.errors,tally] at *
    grind

theorem changeBase (B : Rank α) (E C : Mask α) (l : List α) :
    errors B B E C l + 2 * tally (pick B (join E C) allItems) l ≤
    tally (pick B E allItems) l + tally (pick B C allItems) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp (D : Mask α) (sub : Sub D (join E C))
        (p : pick B (join E C) allItems x t) : pick B D allItems x t :=
      ⟨trivial,Rank.smaller (fun y h => Or.imp (sub y) id h) p.2⟩
    have := imp E (fun _ => Or.inl)
    have := imp C (fun _ => Or.inr)
    simp only [errors,tally] at *
    grind

theorem distance (xs : List α) (full : ∀ x, x ∈ xs)
    (B : Rank α) (E C : Mask α) (l : List α) :
    errors B B E C l + B.r E + B.r C ≤ 2 * B.r (join E C) := by
  have := changeBase B E C l
  have := total B E allItems l
  have := total B C allItems l
  have := total B (join E C) allItems l
  have m (D : Mask α) (s : Sub D (join E C)) :=
    mono B xs full (show Sub (pool D allItems l) (pool (join E C) allItems l)
      from fun y h => Or.imp (s y) id h)
  have := m E (fun _ => Or.inl)
  have := m C (fun _ => Or.inr)
  omega

theorem cost (xs : List α) (full : ∀ x, x ∈ xs)
    (da : Dominates R A) (db : Dominates R B)
    (same : A.r allItems = B.r allItems)
    (eq : B.r E = B.r C) (l : List α) :
    errors A B E C l ≤ 2 * ((R.r allItems - A.r allItems) +
      (B.r (join E C) - B.r E)) := by
  have gap {M : Rank α} (d : Dominates R M) :
      tally (pick R E allItems) l + M.r allItems ≤
      tally (pick M E allItems) l + R.r allItems := by
    have z := d (fun _ => False) E (fun _ h => h.elim)
    rw [M.zero,R.zero] at z
    have := d (pool E allItems l) allItems (fun _ _ => trivial)
    have := total M E allItems l
    have := total R E allItems l
    omega
  have := gap da
  have := gap db
  have := BatchSpan.count da db E l
  have := triangle A B E C l
  have := distance xs full B E C l
  omega

theorem batch (xs : List α) (full : ∀ x, x ∈ xs)
    (da : Dominates R A) (db : Dominates R B)
    (same : A.r allItems = B.r allItems) (eq : B.r E = B.r C)
    (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (run : ∀ D, ∃ l, BatchCells.bill test bs D ≤ errors A B E C l) :
    bs.length ≤ 4 * ((R.r allItems - A.r allItems) +
      (B.r (join E C) - B.r E)) := by
  rw [show 4 = 2*2 from rfl, Nat.mul_assoc]
  apply BatchCells.bound test cs bs coins good
  intro D
  obtain ⟨l,le⟩ := run D
  exact Nat.le_trans le (cost xs full da db same eq l)
end
end LinearMatroid.PrefixPivot
