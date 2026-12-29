import LinearMatroid.StrictGame

/-! A one-sided experiment may change the optimisation problem before
any winner is known. The surplus is twice the rank minus the size. -/
namespace LinearMatroid.SurplusGame
open Classical LocalOrder Noisy Freeze StrictGame
noncomputable section
variable {α : Type}

/-- Arbitrary later reports Z cost their local errors plus at most
one charge per winner of the replacement problem outside the old answer. -/
theorem carry (G F : α → List α → Prop) (I Z : Mask α) (xs : List α) :
    mistakes (join I Z) G xs ≤ mistakes I G xs + mistakes Z F xs +
      tally (fun x t => F x t ∧ ¬ G x t) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [mistakes, tally, join] at *
    grind

/-- In M/C, trim to X. Count the removed winners against rank lost
and false positives of the child relative to the ORIGINAL optimum. -/
theorem projected (M : Rank α) (C X : Mask α) (apart : ∀ x, X x → ¬ C x)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    misses M C X xs + M.r allItems ≤ M.r (join C X) +
      tally (fun x t => pick M C (rest C) x t ∧ ¬ X x) xs := by
  let H := pick M C (rest C)
  let F := pick M C X
  have sum (ys : List α) : misses M C X ys + tally H ys ≤
      tally F ys + tally (fun x t => H x t ∧ ¬ X x) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a : H x t → takeItem M allItems x t := lift M C x t
      have b : H x t → X x → F x t := fun p q =>
        ⟨q, Rank.smaller (fun y u => Or.imp id (fun h => ⟨h.1,apart y h.2⟩) u) p.2⟩
      change misses M C X (x::t) + tally H (x::t) ≤ _
      unfold misses at *
      change tally (fun x t => F x t ∧ ¬takeItem M allItems x t) (x::t) + _ ≤ _
      change tally (fun x t => F x t ∧ ¬takeItem M allItems x t) t + _ ≤ _ at ih
      simp only [tally] at ih ⊢
      grind
  have h := total M C (rest C) xs
  have f := total M C X xs
  rw [show pool C (rest C) xs = allItems by
    funext x; simp [pool,rest,seen,allItems,full]; exact em (C x)] at h
  rw [show pool C X xs = join C X by funext x; simp [pool,seen,join,full]] at f
  have a := sum xs
  dsimp only [H,F] at a
  omega

/-- A projected deletion can pay for either kind of damage. -/
theorem deletion (pen e loss bad : Nat) (price : 2 ≤ pen)
    (damage : e + loss ≤ bad) :
    pen*e + 2*loss ≤ pen*bad := by
  have := Nat.mul_le_mul_left pen damage
  rw [Nat.mul_add] at this
  have := Nat.mul_le_mul_right loss price
  omega

/-- Accumulate experiments with adaptive continuations. The last
argument is the starting surplus. Costs include all paid requests. -/
inductive Path (b k : Rat) : Rat → Rat → Rat → Rat → Prop
  | exit {s : Rat} : s ≤ 0 → Path b k 0 0 0 s
  | step {q e c s i f a u w : Rat} : Path b k q e c s →
      u ≤ b*i + s - k*f - a → w ≤ f+e → Path b k (i+q) w (a+c) u
  | mix {q e c s q' e' c' s' p : Rat} : 0 ≤ p → p ≤ 1 →
      Path b k q e c s → Path b k q' e' c' s' →
      Path b k (p*q+(1-p)*q') (p*e+(1-p)*e') (p*c+(1-p)*c') (p*s+(1-p)*s')

theorem telescope {b k q e c s : Rat} (hk : 0 ≤ k) (p : Path b k q e c s) :
    s + k*e + c ≤ b*q := by
  induction p with
  | exit h => grind
  | step _ _ err ih =>
    have := Rat.mul_le_mul_of_nonneg_left err hk
    grind
  | @mix q e c s r f a u t pos cap _ _ ih jh =>
    have := Rat.mul_le_mul_of_nonneg_left ih pos
    have := Rat.mul_le_mul_of_nonneg_left jh (show 0 ≤ 1-t by grind)
    grind

/-- Multiply volume by 4b to clear the repair sampling denominator. -/
theorem volume (b n calls err repair : Rat) (hb : 8 ≤ b)
    (he : 0 ≤ err) (hc : 0 ≤ calls)
    (bill : (b+1)*calls + 64*b*b*err ≤ b*n)
    (square : 4*b*repair ≤ n + 128*b*b*err) :
    4*b*(calls+repair) ≤ (4*b-1)*n := by
  have nn := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ b by grind)) he
  have cut : (2*b-2)*calls ≤ (2*b-2)*n := by
    have h := Rat.mul_le_mul_of_nonneg_left bill (show 0 ≤ 2*b-2 by grind)
    have := Rat.mul_nonneg (show 0 ≤ 2*b-2 by grind) nn
    have := Rat.mul_nonneg (show 0 ≤ b-1 by grind) hc
    apply Rat.le_of_mul_le_mul_left _ (show 0 < b by grind)
    grind
  grind

/-- At sample rate 1/2 the rejection bound is m - 2h.
Here h is the corank in a contraction. -/
theorem filter (b m h q fee : Rat) (hb : 8 ≤ b) (hm : 0 < m) (hh : 0 ≤ h)
    (small : 4*b*h ≤ (b-4)*m)
    (reject : m-2*h ≤ q) (budget : 4*fee ≤ m) :
    (b+1)*m/2 + fee < (b-1)*q := by
  have := Rat.mul_le_mul_of_nonneg_left reject (show 0 ≤ b-1 by grind)
  grind

end
end LinearMatroid.SurplusGame
