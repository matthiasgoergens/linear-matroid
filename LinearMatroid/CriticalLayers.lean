import LinearMatroid.CriticalDensity
import LinearMatroid.PackingDepth

namespace LinearMatroid.CriticalLayers
open Classical LocalOrder Noisy
noncomputable section
variable {α : Type}

/-- Predictions stay on the original pieces. Compare their reference
answers F through contraction K, deletion D and restoration G. -/
theorem lift (F K D G : α → List α → Prop) (W : Mask α) (xs : List α)
    (contract : ∀ x t, K x t → F x t) :
    mistakes W G xs + tally K xs ≤ mistakes W F xs + tally F xs +
      tally (fun x t => K x t ∧ ¬ D x t) xs +
      tally (fun x t => D x t ∧ ¬ G x t) xs := by
  induction xs with
  | nil => simp [mistakes,tally]
  | cons x t ih =>
    have := contract x t
    simp only [mistakes,tally] at ih ⊢
    grind

end

/-- Sorting a layer by longest chain length. A strict increase
along comparable pairs implies a common level is an antichain. -/
theorem layer {α : Type} (lt : α → α → Prop) (height : α → Nat)
    (step : ∀ x y, lt x y → height x < height y)
    (x y : α) (same : height x = height y) : ¬ lt x y ∧ ¬ lt y x :=
  ⟨fun h => Nat.ne_of_lt (step _ _ h) same,
   fun h => Nat.ne_of_lt (step _ _ h) same.symm⟩

/-- Remove long chains until height times w is at most m.
The selected chains fit the w-name budget. -/
theorem chains (lengths : List Nat) (w m : Nat) (pos : 0 < m)
    (large : ∀ l ∈ lengths, m < l*w) (total : lengths.sum ≤ m) :
    lengths.length ≤ w := by
  have bound : lengths.length * m ≤ lengths.sum * w := by
    clear total
    induction lengths with
    | nil => simp
    | cons x xs ih =>
      have t := large x (by simp)
      have u := ih (fun y h => large y (by simp [h]))
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_comm w m]
  exact Nat.le_trans bound (Nat.mul_le_mul_right w total)

/-- At most t blocks per discarded level, with w = t * factor. -/
theorem smallLevels (lost h t factor m : Nat) (few : lost ≤ h*t)
    (short : h*(t*factor) ≤ m) : lost*factor ≤ m := by
  rw [← Nat.mul_assoc] at short
  exact Nat.le_trans (Nat.mul_le_mul_right _ few) short

/-- Sum of target rank over missing volume plus the lower-tail
deficit of retained blocks, in common scaled units. -/
theorem density (target kept missing actual rest low high : Nat)
    (total : target*(kept+missing) ≤ actual+rest)
    (split : actual+low = target*kept+high) :
    target*missing+low ≤ rest+high := by
  rw [Nat.mul_add] at total
  omega

/-- Approximate uniform density follows by testing the complementary
contraction, provided the whole block is not deficient. -/
theorem uniform (r sub n s p q excess deficit : Nat)
    (large : p*n ≤ q*r+deficit)
    (cap : q*r+p*s ≤ q*sub+p*n+excess) :
    p*s ≤ q*sub+excess+deficit := by omega

end LinearMatroid.CriticalLayers
