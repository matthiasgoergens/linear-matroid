import LinearMatroid.LeakageRate

/-! Charging one contraction for predictions on an arbitrary subfamily
of groups. See PARTIAL_LEAKAGE.md. -/
namespace LinearMatroid.PartialLeakage
open Classical LocalOrder LeakageRate
variable {α : Type}

theorem complement (s : Rat) (bs : List Bool) :
    mass (1-s) (bs.map Bool.not) = mass s bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,mass,mass,ih]
    cases b <;> simp <;> grind

/-- At time u the outsider arrives. Group mates have the higher
inclusion rate s of the label being moved earlier. -/
theorem earlier (s u : Rat) (h : 0 ≤ u ∧ u ≤ s ∧ s ≤ 1)
    (bs : List Bool) (k : Nat) (size : bs.length ≤ k) :
    u^k * mass s bs ≤ s^k * mass u bs := by
  have a := likelihood (1-s) (1-u) (by grind) (bs.map Bool.not) k (by simpa)
  rw [complement,complement,show 1-(1-u) = u by grind,show 1-(1-s) = s by grind] at a
  exact a

def localWin (M : Rank α) (C : Mask α) (group : α → Mask α)
    (x : α) (t : List α) := pick M C (group x) x t

/-- Every global winner in U remains a local winner except for a
single shared allowance r(C), even when C meets the groups. -/
theorem missed (M : Rank α) (C U : Mask α) (group : α → Mask α)
    (self : ∀ x, U x → group x x) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => U x ∧ takeItem M allItems x t ∧
      ¬ localWin M C group x t) xs ≤ M.r C := by
  have aux (ys : List α) :
      tally (fun x t => U x ∧ takeItem M allItems x t ∧
        ¬ localWin M C group x t) ys + tally (pick M C allItems) ys ≤
      tally (takeItem M allItems) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a : pick M C allItems x t → takeItem M allItems x t :=
        fun e => ⟨trivial,Rank.smaller (fun _ v => .inr v) e.2⟩
      have b : pick M C allItems x t → U x → localWin M C group x t :=
        fun e u => ⟨self x u,Rank.smaller
          (fun _ v => v.imp_right (fun w => ⟨w.1,trivial⟩)) e.2⟩
      simp only [tally]
      grind
  have a := total M C allItems xs
  have b := greedy_rank M allItems xs
  rw [show pool C allItems xs = allItems by funext x; simp [pool,seen,allItems,full]] at a
  rw [show seen allItems xs = allItems by funext x; simp [seen,allItems,full]] at b
  have := aux xs
  omega

/-- Any lower bound on the global count on U gives an unweighted
certificate for the symmetric difference, valid on every order. -/
theorem certificate (M : Rank α) (C U : Mask α) (group : α → Mask α)
    (self : ∀ x, U x → group x x) (xs : List α) (full : ∀ x, x ∈ xs)
    (lo : Nat) (floor : lo ≤ tally (fun x t => U x ∧ takeItem M allItems x t) xs) :
    tally (fun x t => U x ∧ ¬ (takeItem M allItems x t ↔ localWin M C group x t)) xs + lo ≤
      tally (fun x t => U x ∧ localWin M C group x t) xs + 2 * M.r C := by
  have eq (ys : List α) :
      tally (fun x t => U x ∧ ¬ (takeItem M allItems x t ↔ localWin M C group x t)) ys +
      tally (fun x t => U x ∧ takeItem M allItems x t) ys =
      tally (fun x t => U x ∧ localWin M C group x t) ys +
      2 * tally (fun x t => U x ∧ takeItem M allItems x t ∧
        ¬ localWin M C group x t) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [tally]
      grind
  have := eq xs
  have := missed M C U group self xs full
  omega

end LinearMatroid.PartialLeakage
