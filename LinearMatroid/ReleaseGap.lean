import LinearMatroid.MaskLayers

/-! Comparing a released minor with the two released slices. -/
namespace LinearMatroid.ReleaseGap
open Classical LocalOrder Freeze MaskLayers
noncomputable section
variable {α : Type}

def gap (M : Rank α) (A Z : Mask α) :=
  M.r Z + M.r A - (M.r (meet A Z) + M.r (join A Z))

theorem expand (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A Z : Mask α) :
    gap M A Z + M.r (meet A Z) + M.r (join A Z) = M.r Z + M.r A := by
  have h := dr M xs full (show Sub (meet A Z) Z from fun _ p => p.2) A
  rw [show join Z A = join A Z by funext x; simp [join,or_comm],
      show join (meet A Z) A = A by funext x; simp only [join,meet]; grind] at h
  unfold gap
  omega

/-- With the same candidates, the extra winners after releasing
contractions are exactly the difference of the rank increments. -/
def extra (M : Rank α) (C D X : Mask α) (xs : List α) :=
  tally (fun x t => pick M C X x t ∧ ¬ pick M D X x t) xs

theorem count (M : Rank α) {C D : Mask α} (sub : Sub C D)
    (X : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    extra M C D X xs + M.r (join D X) + M.r C =
      M.r (join C X) + M.r D := by
  have h (ys : List α) : extra M C D X ys + tally (pick M D X) ys =
      tally (pick M C X) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have inc : pick M D X x t → pick M C X x t :=
        fun w => ⟨w.1,Rank.smaller (fun y p => Or.imp (sub y) id p) w.2⟩
      simp only [extra,tally] at *
      split <;> split <;> split <;> grind
  have eq (U : Mask α) : pool U X xs = join U X := by
    funext x; simp [pool,join,seen,full]
  have c := total M C X xs
  have d := total M D X xs
  rw [eq] at c d
  have := h xs
  omega

/-- X is the early free slice and Y the late free slice. C is
contracted globally. The two extras are opposite directional errors. -/
theorem identity (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A C X Y : Mask α) (early : Sub X A) (late : ∀ x, Y x → ¬ A x) :
    let W := join C X
    let U := join W Y
    extra M (meet A C) C X xs + gap M A W = gap M A C ∧
    extra M W (join A C) Y xs + gap M A W = gap M A U := by
  intro W U
  have l := count M (show Sub (meet A C) C from fun _ h => h.2) X xs full
  have r := count M (show Sub W (join A C) from
    fun x h => h.elim Or.inr (fun p => Or.inl (early x p))) Y xs full
  have c := expand M xs full A C
  have w := expand M xs full A W
  have u := expand M xs full A U
  have aw : join A W = join A C := by
    funext x; have := early x; simp only [W,join]; grind
  have mw : meet A W = join (meet A C) X := by
    funext x; have := early x; simp only [W,meet,join]; grind
  have mu : meet A U = meet A W := by
    funext x; have := late x; simp only [U,join,meet]; grind
  have au : join A U = join (join A C) Y := by
    funext x; have := early x; simp only [U,W,join]; grind
  rw [mu,au] at u
  rw [aw,mw] at w
  rw [mw] at u
  change extra M (meet A C) C X xs + M.r W + _ = _ at l
  change _ = M.r U + _ at r
  omega

theorem refine (cost left right err c u lc lu rc ru : Nat)
    (step : cost ≤ c+u) (l : left ≤ lc+lu) (r : right ≤ rc+ru)
    (tri : err ≤ cost + left + right) :
    err ≤ (c + lc + rc) + (u + lu + ru) := by omega

end
/-- The squared prediction penalty splits into variance and
distance from the marginal. -/
theorem penalty (p u : Rat) :
    p*(u-1)*(u-1) + (1-p)*u*u = p*(1-p) + (u-p)*(u-p) := by grind

/-- Changing a bit changes the loss of an inherited forecast by at
most one, regardless of the change in the conditional prior. -/
theorem flip (u : Rat) (lo : 0 ≤ u) (hi : u ≤ 1) :
    (u-1)*(u-1) ≤ u*u + 1 ∧ u*u ≤ (u-1)*(u-1) + 1 := by grind

/-- Per-coordinate bound on the advantage of optimising the forecast,
avoiding square roots in the quantitative estimate. -/
theorem advantage (L d t : Rat) :
    4*t*(L*d - t*d*d) ≤ L*L := by
  by_cases h : 0 ≤ L-2*t*d
  · have := Rat.mul_nonneg h h
    grind
  · have q : 0 ≤ 2*t*d-L := by grind
    have := Rat.mul_nonneg q q
    grind

/-- The parent and child regularised costs lose at most the
approximation error when recovering the unregularised statistic. -/
theorem transfer (parent child raw sliced vp vc t err : Rat)
    (upper : raw + t*vp ≤ parent + err)
    (lower : child ≤ sliced + t*vc) :
    raw - sliced ≤ parent - child + t*(vc-vp) + err := by grind

/-- Sum the own-coin identity over all labels, after clearing
denominators. The second entry counts discrepancies on free labels. -/
theorem amplify (a b : Nat) (rows : List (Nat × Nat))
    (coin : ∀ x ∈ rows, a*x.1 = b*x.2) :
    a*(rows.map Prod.fst).sum = b*(rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have h := coin x (by simp)
    have t := ih (fun y hy => coin y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,h,t]

end LinearMatroid.ReleaseGap
