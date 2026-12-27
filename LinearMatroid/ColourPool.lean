import LinearMatroid.SquareRepair
import LinearMatroid.SeamRepair

/-! One colour cut captures all outside winners on its opposite side.
Positions are only needed for the separate transport bill. -/
namespace LinearMatroid.ColourPool
open LocalOrder SquareRepair
variable {α : Type}

/-- Release rows in A, offering all outsiders outside A. -/
def test (M : Rank α) (B A : Mask α) :=
  corner M B (fun y => B y ∧ ¬ A y) (fun y => ¬ B y ∧ ¬ A y)

/-- The same test captures a winner even if more outsiders had
been offered locally and only some local rows had been released. -/
theorem capture (M : Rank α) (B A U W : Mask α)
    (rows : Sub U A) (offer : ∀ y, ¬ B y → ¬ A y → W y)
    (x : α) (t : List α) (out : ¬ B x) (off : ¬ A x)
    (win : corner M B (fun y => B y ∧ ¬ U y) W x t) :
    test M B A x t := by
  refine ⟨.inr ⟨out,off⟩, Rank.smaller ?_ win.2⟩
  intro y hy
  rcases hy with h | ⟨seen,h|h⟩
  · exact .inl ⟨h.1,fun u => h.2 (rows y u)⟩
  · by_cases u : U y
    · exact .inr ⟨seen,.inl ⟨h.1,fun p => p.2 u⟩⟩
    · exact .inl ⟨h.1,u⟩
  · exact .inr ⟨seen,.inr (offer y h.1 h.2)⟩

theorem cover (M : Rank α) (B : Mask α) (block : α → Fin q)
    (cuts : List (Fin q → Prop))
    (sep : ∀ i j, i ≠ j → ∃ c ∈ cuts, c i ∧ ¬ c j)
    (i : Fin q) (U W : Mask α)
    (rows : ∀ y, U y → block y = i)
    (offer : ∀ y, ¬ B y → block y ≠ i → W y)
    (x : α) (t : List α) (out : ¬ B x) (off : block x ≠ i)
    (win : corner M B (fun y => B y ∧ ¬ U y) W x t) :
    ∃ c ∈ cuts, test M B (fun y => c (block y)) x t := by
  obtain ⟨c,hc,yes,no⟩ := sep i (block x) (Ne.symm off)
  refine ⟨c,hc,capture M B _ U W ?_ ?_ x t out no win⟩
  · intro y hy
    exact (rows y hy).symm ▸ yes
  · intro y by' hy
    exact offer y by' (fun e => hy (e.symm ▸ yes))

/-- Aggregate the squared transport bills of the colour boundaries. -/
theorem transport (counts areas : List Nat) (runs D : Nat)
    (len : counts.length ≤ runs) (cost : areas.sum ≤ D)
    (charge : (counts.map fun x => x*x).sum ≤ areas.sum) :
    counts.sum * counts.sum ≤ runs * D :=
  Nat.le_trans (SeamRepair.squareSum counts)
    (Nat.mul_le_mul len (Nat.le_trans charge cost))

end LinearMatroid.ColourPool
