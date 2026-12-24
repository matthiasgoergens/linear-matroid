import LinearMatroid.ThresholdCover
import LinearMatroid.Noisy

/-! Sampling whole bundles of identical transversal rows. -/
namespace LinearMatroid.BlockerMenu
open Classical Repair FreeRows ThresholdCover
noncomputable section
variable {α : Type}

/-- Removing one bundle costs at most the keys assigned to that
bundle. Adding it can match d extra cheap keys. Thus a bundle with
fewer than d cheap ordinary neighbours uses a hidden key. -/
theorem forced (d before after ordinary hidden : Nat)
    (augment : before + d ≤ after)
    (restrict : after ≤ before + ordinary + hidden)
    (short : ordinary < d) : 0 < hidden := by omega

/-- Removing sampled copies cannot introduce a new greedy winner.
Here old and new are matching ranks on prefixes, with d extra
slots on the new side. The square inequality follows from diminishing
returns by representing unused slots with contracted private keys. -/
theorem persists (old oldNext new newNext : Nat)
    (square : oldNext + new ≤ newNext + old)
    (win : old < oldNext) : new < newNext := by omega

/-- One coin per bundle, regardless of the number of copies. The
witness can use a different cheap prefix at every row. -/
theorem misses (c : Nat) (xs : List α) (nd : xs.Nodup)
    (bad uses : Mask α → α → Prop) (h : Nat)
    (charge : ∀ S i, bad S i → uses (add i S) i)
    (matching : ∀ S, sampled uses S xs ≤ h) :
    massD c xs (fun S => count (bad S) xs) ≤
      (c+1) * massD c xs (fun _ => h) := by
  refine Nat.le_trans (mono c xs _ (fun S => reports uses S xs) ?_)
    (bound c xs nd uses h matching)
  intro S
  unfold reports
  clear matching nd
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [count,List.map_cons,List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    unfold bit
    have := charge S x
    split <;> split <;> grind

/-- A maximal degree-capped subgraph gives either many short rows
outside saturated keys, or many fully loaded rows. -/
theorem packing (n d b edges full sat : Nat)
    (budget : edges ≤ d*n) (load : b*sat ≤ edges)
    (m few : Nat) (dichotomy : m ≤ full + few) (low : 2*few ≤ m) :
    b*sat ≤ d*n ∧ m ≤ 2*full := by omega

/-- While fewer than m/4 targets were seen, a new uniform key
hits at least d*m/(4*n) new targets in conditional expectation.
The conclusion is scaled by 4*n. -/
theorem drift (m full seen fresh d : Nat) (many : m ≤ 2*full)
    (small : 4*seen ≤ m) (edges : d*(full-seen) ≤ fresh) :
    d*m ≤ 4*fresh := by
  have h := Nat.mul_le_mul_left d (show m ≤ 4*(full-seen) by omega)
  grind

/-- Use the noisy score measured against previous waves. The initial
transversal deletion F costs another 96|F| at the chosen wave. -/
theorem wave (g f miss d z : Nat) (h : Nat → Nat) (start : h 0 = 0)
    (step : ∀ j, j < d → h (j+1) ≤ 97*h j + z)
    (covered : g ≤ f + miss + h d) :
    96*g + z ≤ 96*(f+miss) + 97^d*z := by
  have := Noisy.score h d z start step
  omega

end
end LinearMatroid.BlockerMenu
