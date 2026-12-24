import LinearMatroid.FreeRows

/-! Sample the rows of an arbitrary incidence system. The target rows
are fixed before sampling and have distinct desired labels. -/
namespace LinearMatroid.TransversalNomination
open Classical Repair FreeRows
noncomputable section
variable {α : Type}

/-- Rank before and through the target with and without the new row.
An earlier unmatched competitor would raise the first rank already. -/
theorem newTarget (before through before' through' : Nat)
    (old : through = before) (fresh : before' < through')
    (oneRow : through' ≤ through + 1)
    (blocked : Prop) (augment : blocked → before < before') : ¬ blocked := by
  intro bad
  have := augment bad
  omega

/-- For a sampled row whose target lost, freeing that row before
the target would increase the prefix rank, which is impossible. -/
theorem occupied (before through : Nat) (miss : through = before)
    (early : Prop) (augment : ¬ early → before < through) : early := by
  by_cases h : early
  · exact h
  have := augment h
  omega

/-- Charge a target absent even with its own row sampled. -/
theorem insertMass (c : Nat) (xs : List α) (nd : xs.Nodup)
    (bad : Mask α → Mask α) (ys : List α) (sub : ys ⊆ xs) :
    massD c xs (fun S => count (fun i => bad (add i S) i) ys) =
      (c+1) * massD c xs (fun S => count (fun i => S i ∧ bad S i) ys) := by
  induction ys with
  | nil =>
    have z := plus c xs (fun _ => 0) (fun _ => 0)
    simp only [Nat.add_zero] at z
    simp [count,show massD c xs (fun _ => 0) = 0 by omega]
  | cons i ys ih =>
    have e := coin c xs nd i (sub (by simp)) (fun S => bit (bad (add i S) i))
      (fun S => by rw [show add i (add i S) = add i S by funext y; simp [add]])
    have eq (S : Mask α) :
        (if S i then bit (bad (add i S) i) else 0) = bit (S i ∧ bad S i) := by
      by_cases h : S i
      · rw [show add i S = S by funext y; simp [add]; grind]
        simp [bit,h]
      · simp [bit,h]
    simp only [eq] at e
    have t := ih (fun y hy => sub (by simp [hy]))
    simp only [count,List.map_cons,List.sum_cons,plus,Nat.mul_add] at t ⊢
    rw [e,t]

/-- The analysis rows ys nominate distinct targets after deleting H.
bad S i says that target i is absent from F(S). The counts named
output, size and hit are |W|, |F| and |H ∩ F|. -/
theorem coverage (c : Nat) (xs : List α) (nd : xs.Nodup)
    (ys : List α) (sub : ys ⊆ xs) (bad : Mask α → Mask α)
    (output size hit : Mask α → Nat)
    (charge : ∀ S, count (fun i => S i ∧ bad S i) ys ≤ hit S)
    (split : ∀ S, ys.length ≤ output S + size S +
      count (fun i => bad (add i S) i) ys) :
    massD c xs (fun _ => ys.length) ≤ massD c xs output + massD c xs size +
      (c+1) * massD c xs hit := by
  have h := mono c xs (fun _ => ys.length) _ split
  simp only [plus,insertMass c xs nd bad ys sub] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mono _ _ _ _ charge)) _)

/-- All counts can be scaled by a common denominator. Here b is
the inverse row probability and q bounds rank. -/
theorem score (q d b g w f h e : Nat) (coverage : g ≤ w + f + b*h)
    (many : q ≤ d*g) (small : 4*d*97*f ≤ q) (few : 4*d*b*h ≤ q)
    (restore : e ≤ f) : q + 2*d*96*e ≤ 2*d*w := by
  have := Nat.mul_le_mul_left (4*d) coverage
  have := Nat.mul_le_mul_left (4*d*96) restore
  grind

/-- With inverse rank fraction b and L = t+1, bound both the
nomination loss and the total charged recursive volume. -/
theorem nested (b L d : Nat) (levels : 1 ≤ L) (pos : 0 < b) (large : 1024*d*L ≤ b) :
    4*d*97 ≤ b ∧ 233*b + 240*16*L*d < 240*b := by
  have := Nat.mul_le_mul_left (1024*d) levels
  grind

end
end LinearMatroid.TransversalNomination
