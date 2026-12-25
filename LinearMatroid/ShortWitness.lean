import LinearMatroid.LocalOrder

/-! Count short spanning witnesses by the distinct labels they force
greedy to skip, without any packing or disjointness assumption. -/
namespace LinearMatroid.ShortWitness
open Classical LocalOrder
variable {α : Type}

theorem charge (M : Rank α) (Z R : Mask α) (xs : List α)
    (W : α → Mask α)
    (span : ∀ x, M.r (add x (pool Z (W x) xs)) = M.r (pool Z (W x) xs)) :
    tally (fun x t => R x ∧ Sub (pool Z (W x) xs) (pool Z R t)) xs +
      M.r (pool Z R xs) ≤ sizeOfMask R xs + M.r Z := by
  let mark := fun x t => R x ∧ Sub (pool Z (W x) xs) (pool Z R t)
  have aux (ys : List α) :
      tally mark ys + tally (pick M Z R) ys ≤ sizeOfMask R ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have no : mark x t → ¬ pick M Z R x t := by
        intro h p
        have bad := Rank.smaller h.2 p.2
        rw [span] at bad
        omega
      have a : mark x t → R x := And.left
      have b : pick M Z R x t → R x := And.left
      unfold sizeOfMask at *
      simp only [tally]; grind
  change tally mark xs + _ ≤ _
  have := aux xs
  have := total M Z R xs
  omega

end LinearMatroid.ShortWitness

namespace LinearMatroid.ShortWitness

/-- If a different feasible completion changes a bit, a fundamental
exchange changing it remains. Hence exposing all neighbours forces
the bit, without requiring the reveal rule to know those neighbours. -/
theorem forced {α : Type} (ok : Mask α → Prop) (G : Mask α)
    (edge : α → α → Prop)
    (exchange : ∀ H, ok H → ∀ x, ¬(G x ↔ H x) →
      ∃ y, edge x y ∧ ¬(G y ↔ H y))
    (known : Mask α) (x : α) (closed : ∀ y, edge x y → known y)
    (H : Mask α) (feasible : ok H) (agree : ∀ y, known y → (G y ↔ H y)) :
    G x ↔ H x := by
  apply Classical.byContradiction
  intro change
  obtain ⟨y, e, diff⟩ := exchange H feasible x change
  exact diff (agree y (closed y e))

/-- Keep x in the later pass and expose all its forward neighbours
early. A union bound suffices, conditional on x staying late. -/
theorem capture (p bad d joint : Rat) (nonneg : 0 ≤ p)
    (choice : 2*(d+1)*p = 1) (miss : bad ≤ d*p)
    (coins : joint = p*(1-bad)) : 1 ≤ 4*(d+1)*joint := by
  have h : 4*(d+1)*joint = 2*(1-bad) := by
    have := congrArg (fun z => z*(1-bad)) choice
    grind
  grind

end LinearMatroid.ShortWitness
