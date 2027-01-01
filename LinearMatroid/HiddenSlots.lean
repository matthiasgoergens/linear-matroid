import LinearMatroid.TransversalNomination

/-! Sampling rows with arbitrary capacities and a two-sided obstruction. -/
namespace LinearMatroid.HiddenSlots
open Classical Repair FreeRows TransversalNomination
noncomputable section

/-- If all d new positions can already be filled from strictly earlier
unselected labels, the target cannot acquire a marginal. -/
theorem stillMissing (before through before' through' d : Nat)
    (miss : through = before) (slots : through' ≤ through + d)
    (fill : before + d ≤ before') : through' ≤ before' := by omega

theorem omitted {α : Type} (c : Nat) (xs : List α) (nd : xs.Nodup)
    (ys : List α) (sub : ys ⊆ xs) (bad : Mask α → Mask α)
    (lost size hit : Mask α → Nat) (exceptions : Nat)
    (charge : ∀ S, count (fun i => S i ∧ bad S i) ys ≤ hit S)
    (split : ∀ S, lost S ≤ exceptions + size S + count (fun i => bad (add i S) i) ys) :
    massD c xs lost ≤ massD c xs (fun _ => exceptions) + massD c xs size +
      (c+1) * massD c xs hit := by
  have h := mono c xs lost _ split
  simp only [plus,insertMass c xs nd bad ys sub] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mono _ _ _ _ charge)) _)

/-- Pairs of leading and trailing copies are settled. On a complete
triple the remaining multiplicities in primal and dual are complementary. -/
theorem triple (names rank both : Nat) (bound : rank ≤ names) (feasible : both ≤ rank)
    (full : names + rank ≤ names + both) :
    both = rank ∧ 3*names - (names + both) = names + (names - rank) := by omega

/-- A zero-marginal test matching ordinary rank leaves a nonnegative
diminishing residual after peeling off that rank. -/
theorem peel (a b u v : Nat) (small : u ≤ 1) (dr : b ≤ a) (ord : v ≤ u)
    (sameA : a = 0 ↔ u = 0) (sameB : b = 0 ↔ v = 0) (cap : a ≤ 2) :
    u ≤ a ∧ a-u ≤ 1 ∧ b-v ≤ a-u ∧ (v = 0 → b-v = 0) := by omega


variable {α : Type}

/-- Full decomposition for a two-bounded presentation with the same
support as a given matroid on every prefix. -/
theorem decompose (F : Mask α → Nat) (B : Rank α)
    (zero : F (fun _ => False) = 0)
    (dom : ∀ A, B.r A ≤ F A)
    (step : ∀ x A, F A ≤ F (add x A) ∧ F (add x A) ≤ F A + 2)
    (dim : ∀ x A D, Sub A D → F (add x D) + F A ≤ F (add x A) + F D)
    (same : ∀ x A, F (add x A) = F A ↔ B.r (add x A) = B.r A) :
    ∃ Q : Rank α, (∀ A, F A = B.r A + Q.r A) ∧
      (∀ x A, B.r (add x A) = B.r A → Q.r (add x A) = Q.r A) := by
  have aux (x : α) (A D : Mask α) (h : Sub A D) :=
    peel (F (add x A) - F A) (F (add x D) - F D)
      (B.r (add x A) - B.r A) (B.r (add x D) - B.r D)
      (by have := B.step x A; omega)
      (by have := dim x A D h; omega)
      (by have := B.diminish x A D h; omega)
      (by have := same x A; have := step x A; have := B.step x A; omega)
      (by have := same x D; have := step x D; have := B.step x D; omega)
      (by have := step x A; omega)
  refine ⟨⟨fun A => F A - B.r A, by simp [zero], ?_, ?_⟩, ?_, ?_⟩
  · intro x A
    have := aux x A A (fun _ a => a)
    have := B.step x A
    have := step x A
    omega
  · intro x A D h
    have := aux x A D h
    have := aux x D D (fun _ a => a)
    have := B.step x A
    have := B.step x D
    have := step x A
    have := step x D
    have := dom A
    have := dom D
    omega
  · intro A
    exact (Nat.add_sub_of_le (dom A)).symm
  · intro x A h
    simp only [(same x A).mpr h, h]

end
end LinearMatroid.HiddenSlots

namespace LinearMatroid.HiddenSlots

/-- In a collision class at most one surviving target can be correctly
nominated. Empty rows have already been retired. -/
theorem collisions (sizes : List (Nat × Nat))
    (clash : ∀ p ∈ sizes, 2 ≤ p.1 ∧ p.1 ≤ p.2 + 1) :
    (sizes.map Prod.fst).sum ≤ 2 * (sizes.map Prod.snd).sum := by
  induction sizes with
  | nil => simp
  | cons p ps ih =>
    have := clash p (by simp)
    have := ih (fun q h => clash q (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The next round pays only for rows still in collisions.
b is expected cumulative exceptions, f the next pilot size. -/
theorem nextPilot (b f m p q h : Rat)
    (nonneg : 0 ≤ b) (rate : 0 ≤ q) (upper : q ≤ 1)
    (bound : m ≤ 2*(b + h/p)) (cost : f ≤ q*m) :
    b+f ≤ 3*b + 2*q*(h/p) := by
  have := Rat.mul_le_mul_of_nonneg_left bound rate
  have := Rat.mul_le_mul_of_nonneg_right upper nonneg
  grind

end LinearMatroid.HiddenSlots
