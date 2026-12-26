import LinearMatroid.ContextTransfer
import LinearMatroid.Posterior
import LinearMatroid.ScanTotals

/-! Moving experiments before the independent restriction. -/
namespace LinearMatroid.MaskReplay
open Classical ContextTransfer
noncomputable section
variable {α : Type}

-- At most one new entrant, and at most one old winner displaced.
theorem insert (M : Rank α) (A : Mask α) (z : α) (xs : List α) (nd : xs.Nodup) :
    dist (takeItem M A) (takeItem M (add z A)) xs ≤ 2 := by
  let P := takeItem M A
  let Q := takeItem M (add z A)
  have cnt : dist P Q xs + tally Q xs ≤
      tally P xs + (if z ∈ xs then 2 else 0) := by
    induction xs with
    | nil => simp [dist,tally]
    | cons x t ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      specialize ih tail
      have sub (ne : x ≠ z) (h : Q x t) : P x t :=
        restrict_take (fun _ u => Or.inr u) (h.1.resolve_left ne) h
      simp only [dist,tally,List.mem_cons] at ih ⊢
      grind
  have mono : M.r (seen A xs) ≤ M.r (seen (add z A) xs) := by
    by_cases h : z ∈ xs
    · rw [show seen (add z A) xs = add z (seen A xs) by
        funext x; simp only [seen,add]; grind]
      exact (M.step _ _).1
    rw [show seen (add z A) xs = seen A xs by funext x; simp only [seen,add]; grind]
    exact Nat.le_refl _
  unfold P Q at cnt
  rw [greedy_rank, greedy_rank] at cnt
  split at cnt <;> omega

end

-- Sensitivity of the distance between two greedy answers, expressed
-- as four masks on the same enumeration.
theorem sensitivity {α : Type} (A B C D : α → List α → Prop) (xs : List α)
    (left : dist A B xs ≤ 2) (right : dist C D xs ≤ 2) :
    dist A C xs ≤ dist B D xs + 4 := by
  have h := triangle A B C xs
  have g := triangle B D C xs
  rw [symmetric D C] at g
  omega

-- A bucket of size x contributes x^2 ordered collisions. Sum the
-- nonnegative squares (count*x - M)^2 over all code buckets.
theorem collision (xs : List Nat) (count M : Nat) :
    2*count*M*xs.sum ≤ count^2*(xs.map (fun x => x^2)).sum + xs.length*M^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : 2*count*M*x ≤ count^2*x^2 + M^2 := by
      have g : (0 : Int) ≤ ((count : Int)*x-M)^2 := by
        exact Int.sq_nonneg _
      grind
    simp only [List.sum_cons,List.map_cons,List.length_cons]
    grind

theorem packing (codes M pairs : Nat) (pos : 0 < M)
    (lower : M*M ≤ codes*pairs)
    (upper : 2*codes*pairs ≤ 2*codes*M + M*M) : M ≤ 2*codes := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc 2 codes pairs] at upper
  omega

-- One-sided comparison of empirical and fresh distances.
theorem transfer (emp fresh nearEmp nearFresh e₁ e₂ f₁ f₂ t : Nat)
    (test : nearEmp ≤ emp+e₁+e₂)
    (uniform : nearFresh ≤ nearEmp+t)
    (population : fresh ≤ nearFresh+f₁+f₂) :
    fresh ≤ emp+e₁+e₂+f₁+f₂+t := by omega

-- Posterior pairs disagree twice as often as the bit variance.
theorem disagreement (q : Rat) :
    2 * Posterior.var q = q*(1-q) + (1-q)*q := by
  unfold Posterior.var
  grind

theorem centered (q : Rat) :
    4*Posterior.var q + (2*q-1)*(2*q-1) = 1 := by
  unfold Posterior.var
  grind

-- An old transcript is a special case of a refined observation.
theorem refineRisk (q y : Rat) :
    q*(1-y)*(1-y) + (1-q)*y*y = Posterior.var q + (q-y)*(q-y) := by
  unfold Posterior.var
  grind

theorem resample (p b n small large lo hi : Rat)
    (rate : hi-lo = b) (order : 0 ≤ b) (bound : large ≤ n)
    (mono : lo*small ≤ hi*large) (floor : p ≤ lo) (keep : large ≤ small) :
    p*(small-large) ≤ b*n := by
  rw [show hi = b+lo by grind] at mono
  have h₁ := Rat.mul_nonneg order (show 0 ≤ n-large by grind)
  have h₂ := Rat.mul_nonneg (show 0 ≤ lo-p by grind) (show 0 ≤ small-large by grind)
  grind

end LinearMatroid.MaskReplay
