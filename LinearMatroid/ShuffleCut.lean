import LinearMatroid.ImprovingCuts

/-! Two orders agree within each colour. Split on agreement of
the auxiliary optimum with the colour bit. -/
namespace LinearMatroid.ShuffleCut
open Classical LocalOrder ImprovingCuts
noncomputable section
variable {α : Type}

def side (B H : Mask α) (x : α) := ¬ (B x ↔ H x)
def cell (B H : Mask α) (s : Prop) (x : α) := side B H x ↔ s

/-- An outsider and an insider across cells have the same colour. -/
theorem crossing (B H : Mask α) (s : Prop) (x y : α) (hx : H x) (hy : ¬ H y)
    (a : cell B H s x) (b : ¬ cell B H s y) : B x ↔ B y := by
  unfold cell side at *
  grind

/-- A local winner lifts in every shuffle. The order hypotheses
are expressed at the cheaper prefix t of the tested label. -/
theorem lift (M : Rank α) (B H : Mask α) (s : Prop) (support : α → Mask α)
    (ins : ∀ y b, support y b → H b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (self : ∀ y b, H y → support y b → b = y)
    (earlier : α → α → Prop)
    (aux : ∀ y b, ¬ H y → support y b → earlier b y)
    (x : α) (t : List α)
    (shuffle : ∀ y ∈ t, ∀ b, (B b ↔ B y) → earlier b y → b ∈ t)
    (winner : pick M (fun b => H b ∧ ¬ cell B H s b) (cell B H s) x t) :
    takeItem M allItems x t := by
  refine ImprovingCuts.lift M H (cell B H s) support ins span x t ?_ winner
  intro y hy outside b hb inside
  by_cases u : H y
  · rwa [self y b u hb]
  exact shuffle y hy b (crossing B H s b y (ins y b hb) u inside outside) (aux y b u hb)

/-- Expanded child optima keep all original-cell answers. Forcing
the outgoing labels costs at most one error per outgoing label on
the common part of this cell. Moved labels are counted separately. -/
theorem patch (B H J G F : Mask α) (xs : List α)
    (bound : ∀ s : Prop, sizeOfMask (fun x => cell B H s x ∧ cell B J s x ∧ diff G F x) xs ≤
      sizeOfMask (fun x => cell B H s x ∧ diff H J x ∧ (G x ↔ H x)) xs) :
    sizeOfMask (diff G F) xs ≤ sizeOfMask (diff H J) xs +
      sizeOfMask (fun x => diff H J x ∧ (G x ↔ H x)) xs := by
  let loss (s : Prop) (x : α) := cell B H s x ∧ cell B J s x ∧ diff G F x
  let pays (s : Prop) (x : α) := cell B H s x ∧ diff H J x ∧ (G x ↔ H x)
  have count (ys : List α) :
      sizeOfMask (diff G F) ys + sizeOfMask (pays True) ys + sizeOfMask (pays False) ys ≤
      sizeOfMask (diff H J) ys + sizeOfMask (fun x => diff H J x ∧ (G x ↔ H x)) ys +
        sizeOfMask (loss True) ys + sizeOfMask (loss False) ys := by
    unfold loss pays sizeOfMask diff cell side
    induction ys with
    | nil => simp [tally]
    | cons x t ih => simp only [tally]; grind
  have a := count xs
  unfold loss pays at a
  have := bound True
  have := bound False
  omega

end
end LinearMatroid.ShuffleCut
