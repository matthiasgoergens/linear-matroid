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
