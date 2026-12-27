import Std

namespace LinearMatroid.SubmodularPivot

-- A public bundle of optional choices can be minimised out.
theorem eliminate {α β : Type} (meet join : α → α → α) (inf sup : β → β → β)
    (F : α → β → Int) (pick : α → β)
    (best : ∀ a b, F a (pick a) ≤ F a b)
    (sub : ∀ a b u v, F (meet a b) (inf u v) + F (join a b) (sup u v) ≤ F a u + F b v)
    (a b : α) :
    F (meet a b) (pick (meet a b)) + F (join a b) (pick (join a b)) ≤
      F a (pick a) + F b (pick b) :=
  Int.le_trans (Int.add_le_add (best _ _) (best _ _)) (sub a b (pick a) (pick b))

-- Chain support inequality for the Lovasz extension. A records the full
-- prefix and B just the chosen labels of that prefix. Lists need not be sorted.
def sweep {α : Type} (F : (α → Prop) → Int) (take : α → Bool)
    (A B : α → Prop) : List α → Int
  | [] => F B
  | i :: tail =>
    let A' := fun j => j = i ∨ A j
    if take i then
      sweep F take A' (fun j => j = i ∨ B j) tail - (F A' - F A)
    else sweep F take A' B tail

theorem support {α : Type} (F : (α → Prop) → Int) (take : α → Bool)
    (dr : ∀ (A B : α → Prop) (i : α), ¬ A i → (∀ j, B j → A j) →
      F (fun j => j = i ∨ A j) - F A ≤ F (fun j => j = i ∨ B j) - F B)
    (xs : List α) (A B : α → Prop) (nd : xs.Nodup) (fresh : ∀ i ∈ xs, ¬ A i) (h : ∀ j, B j → A j) :
    F B ≤ sweep F take A B xs := by
  induction xs generalizing A B with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    have rest : ∀ j ∈ xs, ¬ (j = i ∨ A j) := by
      intro j hj bad
      cases bad with
      | inl e => exact hi (e ▸ hj)
      | inr ha => exact fresh j (by simp [hj]) ha
    simp only [sweep]
    split
    · have u := ih (fun j => j = i ∨ A j) (fun j => j = i ∨ B j) ht rest
        (fun j hj => Or.imp_right (h j) hj)
      have := dr A B i (fresh i (by simp)) h
      omega
    · exact ih _ _ ht rest (fun j hj => Or.inr (h j hj))

-- Coordinates and widths in units 1/Q. The additive Q covers the final band.
theorem charge (a u b v width mass Q : Int) (hm : 0 ≤ mass)
    (feasible : b ≤ v) (band : width ≤ 2*(a-u)+Q) :
    2*width*mass ≤ (4*((a-b)-(u-v))+2*Q)*mass := by
  apply Int.mul_le_mul_of_nonneg_right _ hm
  omega

theorem coordinate (x a b g Q : Int) :
    (a-4*Q*g-b)^2 + 2*((x-a)*(a-b)+4*Q*g*(a-b)) + (x-a)^2 =
    (x-b)^2 + 16*Q^2*g^2 := by grind

-- All terms including loads multiplied by a common positive denominator.
theorem step (before after excess prox debit repair victims matching : Int)
    (move : after + 2*(prox + 4*debit) ≤ before + 16*victims)
    (pay : repair ≤ 4*debit + victims) (load : victims ≤ 2*matching)
    (rounding : excess ≤ prox + repair) :
    after + 2*excess ≤ before + 36*matching := by omega

end LinearMatroid.SubmodularPivot
