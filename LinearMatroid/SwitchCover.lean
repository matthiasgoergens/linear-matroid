import LinearMatroid.WitnessRuns
import LinearMatroid.ImprovingCuts

namespace LinearMatroid.SwitchCover
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

/-- More contractions can only remove free winners. -/
theorem lost (M : Rank α) (C D A : Mask α) (xs : List α) (sub : Sub C D) :
    tally (fun x t => pick M C A x t ∧ ¬ pick M D A x t) xs +
      tally (pick M D A) xs = tally (pick M C A) xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have h (p : pick M D A x t) : pick M C A x t :=
      ⟨p.1,Rank.smaller (fun _ u => u.imp_left (sub _)) p.2⟩
    simp only [tally] at *
    grind

/-- For a simultaneous change to the prescribed bits, compare both
free answers with the one contracting the union. No intermediate
basis containing that union is required. -/
theorem flip (M : Rank α) (C D A : Mask α) (xs : List α) :
    tally (fun x t => ¬(pick M C A x t ↔ pick M D A x t)) xs ≤
      WitnessRuns.price M (join C D) C A xs +
      WitnessRuns.price M (join C D) D A xs := by
  let E := join C D
  have aux (B : Mask α) (sub : Sub B E) :
      tally (fun x t => pick M B A x t ∧ ¬pick M E A x t) xs ≤
        WitnessRuns.price M E B A xs := by
    have := lost M B E A xs sub
    have := total M B A xs
    have := total M E A xs
    unfold WitnessRuns.price
    omega
  have bound (ys : List α) :
      tally (fun x t => ¬(pick M C A x t ↔ pick M D A x t)) ys ≤
      tally (fun x t => pick M C A x t ∧ ¬pick M E A x t) ys +
      tally (fun x t => pick M D A x t ∧ ¬pick M E A x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have h (p : pick M E A x t) : pick M C A x t ∧ pick M D A x t :=
        ⟨⟨p.1,Rank.smaller (fun _ u => u.imp_left Or.inl) p.2⟩,
         ⟨p.1,Rank.smaller (fun _ u => u.imp_left Or.inr) p.2⟩⟩
      simp only [tally] at *
      grind
  exact Nat.le_trans (bound xs) (Nat.add_le_add
    (aux C (fun _ x => .inl x)) (aux D (fun _ x => .inr x)))

/-- Within one covered segment only the parity of the label's
changes survives. Each actual change can affect one free label. -/
theorem segment (entry flips exit : Nat) (a : entry ≤ 1) (b : exit ≤ 1) :
    entry + flips + exit + (entry + flips + exit) % 2 ≤ 2 * (1 + (flips + 1) / 2) := by
  omega

theorem retired (entry flips : Nat) (a : entry ≤ 1) :
    entry + flips + (entry + flips) % 2 ≤ 2 * (1 + flips / 2) := by
  omega

/-- Grouping the incident moves into periods before summing over
coordinates. The first list entry is the number of changes of the
prescribed label itself, the second its internal reference flips. -/
theorem account (periods : List (Nat × Nat))
    (steps : ∀ p ∈ periods, p.1 ≤ p.2 + 2) :
    (periods.map (fun p => p.1 + p.1 % 2)).sum ≤
      2 * (periods.map (fun p => 1 + (p.2 + 1) / 2)).sum := by
  induction periods with
  | nil => simp
  | cons p ps ih =>
    specialize ih (fun q m => steps q (List.mem_cons_of_mem p m))
    have := steps p (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega
end
end LinearMatroid.SwitchCover
