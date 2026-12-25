import LinearMatroid.Cover

/-!
Parts of QUOTIENTS.md and BLOCK_SELECTION.md in the rank interface of `Cover`.

If every unit marginal of `Q` is a unit marginal of `M`, then on every
order each greedy winner of `Q` is a greedy winner of `M`. Read the
other way, each loser of `M` is a loser of `Q`. `sandwich` restates
`quotient_take` of `Separation` with the hypothesis on strict steps;
`count` and `trans` are added. The arithmetic lemmas
are the accounts for a pivot split and for contracting a dense set.
-/

namespace LinearMatroid.Quotients
open LinearMatroid Classical
noncomputable section
variable {α : Type}

/-- `Q` is a quotient of `M`, stated on single steps. -/
def Quotient (Q M : Rank α) : Prop :=
  ∀ x A, Q.r A < Q.r (add x A) → M.r A < M.r (add x A)

/-- Winners of a quotient are winners, on every order. -/
theorem sandwich {Q M : Rank α} (h : Quotient Q M) {A : Mask α} {x : α}
    {t : List α} (hq : takeItem Q A x t) : takeItem M A x t :=
  ⟨hq.1, h x _ hq.2⟩

/-- The quotient never takes more than the matroid on any suffix. -/
theorem count {Q M : Rank α} (h : Quotient Q M) (A : Mask α) (xs : List α) :
    tally (takeItem Q A) xs ≤ tally (takeItem M A) xs := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    simp only [tally]
    by_cases hq : takeItem Q A x t
    · have hm := sandwich h hq
      simp [hq, hm]; omega
    · simp only [hq, ite_false]
      split <;> omega

/-- Quotients compose. -/
theorem trans {P Q M : Rank α} (h₁ : Quotient P Q) (h₂ : Quotient Q M) :
    Quotient P M := fun x A hp => h₂ x A (h₁ x A hp)

/-- Pivot account. A prefix has rank `ρ` and nullity `ν`, the rest has
`ρ'` and `ν'`. The smaller sides of the two parts fall short of the
total rank by the excursions of the winner minus loser walk. -/
theorem pivot (ρ ν ρ' ν' : Nat) :
    min ρ ν + min ρ' ν' + (ρ - ν) + (ρ' - ν') = ρ + ρ' := by omega

/-- With rank at most corank the excursions are the whole gain. -/
theorem pivot_gain (ρ ν ρ' ν' : Nat) (h : ρ + ρ' ≤ ν + ν') :
    min ρ ν + min ρ' ν' + (ρ - ν) + (ρ' - ν') = min (ρ + ρ') (ν + ν') := by
  omega

/-- Dense set account. Contract `X` of size `x` and rank `ρ` in a
matroid with `n` items of rank `r`. The contraction has `n - x` items
and rank `r - ρ`. Its winners are final, and the others form an
instance of `n - r + ρ` items and rank `ρ`. -/
theorem dense (n r x ρ : Nat) (hr : r ≤ n) (hρ : ρ ≤ r)
    (hxn : x + (r - ρ) ≤ n) :
    (n - x) - (r - ρ) + x = n - r + ρ := by omega

/-- Sampling account in the potential `8 n + 1000 s`, for rank at least
half. The ground set has `2 h` items and corank `s`. A half sample has
nullity `ν`, so its smaller side is at most `ν`, and the filtered
instance has `2 h - 2 ν` items and corank `s - 2 ν`. Verification costs
`2 h`. If `ν` is at least about one percent of `h`, the two bounds and
the verification stay within the bound for the whole. -/
theorem sample (h ν s : Nat) (hν : ν ≤ h) (hs : 2 * ν ≤ s)
    (big : 10 * h ≤ 1016 * ν) :
    (8 * h + 1000 * ν) + 2 * h + (8 * (2 * h - 2 * ν) + 1000 * (s - 2 * ν))
      ≤ 8 * (2 * h) + 1000 * s := by omega

end
end LinearMatroid.Quotients
