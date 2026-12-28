import LinearMatroid.TiltPair
import LinearMatroid.LaminarScreen

/-! Simultaneously demote likely losers and promote likely winners of
a pilot restriction. All three samples use the original label order. -/
namespace LinearMatroid.JointTilt
open Classical
noncomputable section
variable {α : Type}

def lowWins (M : Rank α) (L S : Mask α) :=
  tally (fun x t => L x ∧ takeItem M S x t)

/-- Of the old winners only low winners can disappear in the first
edit. Only high labels enter the restriction in the second edit. -/
theorem lowBudget (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (L S D F : Mask α) (down : Sub D S) (back : ∀ x, S x → ¬ L x → D x)
    (grow : Sub D F) (keep : ∀ x, F x → L x → D x) :
    lowWins M L F xs ≤ lowWins M L S xs := by
  have first (l : List α) :
      lowWins M L D l + tally (takeItem M S) l ≤
      lowWins M L S l + tally (takeItem M D) l := by
    unfold lowWins
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      have h (a : takeItem M S x t) (b : ¬ L x) : takeItem M D x t :=
        restrict_take down (back x a.1 b) a
      simp only [tally]
      grind
  have last (l : List α) : lowWins M L F l ≤ lowWins M L D l := by
    unfold lowWins
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      have h (a : takeItem M F x t) (b : L x) : takeItem M D x t :=
        restrict_take grow (keep x a.1 b) a
      simp only [tally]
      grind
  have rank := LaminarScreen.rankMono M xs full (U := seen D xs) (V := seen S xs)
    (fun y h => ⟨h.1,down y h.2⟩)
  have f := first xs
  rw [greedy_rank,greedy_rank] at f
  have := last xs
  omega

end

/-- Conditional low-label calculation. The retention coin matters
only on the on branch of the pilot. -/
theorem removal (p t u v : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (rate : 0 ≤ t) (mono : u ≤ v) :
    p*t*((1-p)*u+p*v) ≤ p*t*v := by
  have := Rat.mul_nonneg (Rat.mul_nonneg lo rate)
    (Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ v-u by grind))
  grind

/-- Expected counts on n labels. m lows, z pilot survivors, l surviving
lows, d final surviving lows, f all final survivors. -/
theorem surplus (n m z l d f k : Rat)
    (accuracy : 734/1000*n ≤ m + z - 2*l)
    (pilot : 119/200*z ≤ k)
    (budget : 17/40*d ≤ 119/200*l)
    (finalRank : 17/40*d + 7/10*(f-d) ≤ k) :
    (3/10 + 11/40*(734/1000))*n - 225/119*k ≤
      n - (17/40*m + 7/10*(n-m)) - f := by
  grind

theorem recurse (n k : Rat) (nn : 0 ≤ n) (small : k ≤ 265/1000*n) :
    n/2000 ≤ (3/10 + 11/40*(734/1000))*n - 225/119*k - n/5000 := by
  grind

end LinearMatroid.JointTilt
