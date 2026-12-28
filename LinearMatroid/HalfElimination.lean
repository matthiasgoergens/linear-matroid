import LinearMatroid.LocalOrder

/-! Stability of greedy on the exterior when a reserved copy changes sides.
Apply to the rank of the union of two parallel extensions. -/
namespace LinearMatroid.HalfElimination
open Classical LocalOrder
noncomputable section
variable {α : Type}

def changed (M : Rank α) (C D A : Mask α) :=
  fun x xs => pick M C A x xs ∧ ¬ pick M D A x xs

/-- Moving one copy from the end to the front removes at most one
exterior winner. No independence assumption on the reservation. -/
theorem move (M : Rank α) (C A : Mask α) (z : α) (xs : List α) :
    tally (changed M C (add z C) A) xs ≤ 1 ∧
    tally (changed M (add z C) C A) xs = 0 := by
  have sub (x : α) (t : List α) : pick M (add z C) A x t → pick M C A x t := by
    intro h
    refine ⟨h.1,Rank.smaller ?_ h.2⟩
    intro y hy
    exact hy.imp_left (fun a => Or.inr a)
  have split (t : List α) :
      tally (changed M C (add z C) A) t + tally (pick M (add z C) A) t =
        tally (pick M C A) t ∧ tally (changed M (add z C) C A) t = 0 := by
    induction t with
    | nil => simp [tally]
    | cons x t ih =>
      have := sub x t
      simp only [tally,changed]
      grind
  have h := total M C A xs
  have g := total M (add z C) A xs
  rw [show pool (add z C) A xs = add z (pool C A xs) by
    funext x; simp [pool,add,or_assoc]] at g
  have := M.step z C
  have := M.step z (pool C A xs)
  obtain ⟨he,hz⟩ := split xs
  exact ⟨by omega,hz⟩

/-- Saturation at an original prefix which does not split a pair.
The union scan maximises the exterior count with reservations fixed. -/
theorem saturated (r reserved exterior witness : Nat)
    (capacity : reserved + exterior ≤ 2*r)
    (feasible : reserved + witness = 2*r)
    (greedy : witness ≤ exterior) : exterior = witness := by omega

/-- From a nearby reservation with low total deficit to bounds on
each output colour, without knowing which colour is better. -/
theorem prefixBound (r a b u v h loss : Nat)
    (ha : a ≤ r) (hb : b ≤ r)
    (close : u + v ≤ a + b + h)
    (small : 2*r ≤ u + v + loss) :
    r ≤ a + h + loss ∧ r ≤ b + h + loss := by omega

/-- Every incorrect binary guess costs at least one copy error.
At a tie the decoder may choose either value. -/
theorem vote (count truth guess : Nat) (binary : truth ≤ 1)
    (bit : guess ≤ 1) (lo : guess = 0 → count ≤ 1)
    (hi : guess = 1 → 1 ≤ count) :
    (if truth = guess then 0 else 1) ≤
      (count - 2*truth) + (2*truth - count) := by split <;> omega

end
end LinearMatroid.HalfElimination
