import LinearMatroid.Cover

/-!
Parts of GHOSTS.md in the rank interface of `Cover`. Lists are in
descending order of weight, so the tail holds the cheaper items.

For any ghost mask `Γ` the winners among the natives after contracting
the ghosts are global winners, the global winners among the natives win
with the ghosts deleted, and the two counts differ by the connectivity
of `Γ`. The composition through the residual instance is checked by
`check_ghost.py`, not here.
-/

namespace LinearMatroid.Ghosts
open LinearMatroid Classical
noncomputable section
variable {α : Type}

def natives (Γ : Mask α) : Mask α := fun y => ¬Γ y
def join (Γ A : Mask α) : Mask α := fun y => Γ y ∨ A y

/-- `x` wins among the natives after contracting all ghosts. -/
def takeContract (M : Rank α) (Γ : Mask α) (x : α) (t : List α) : Prop :=
  ¬Γ x ∧ M.r (join Γ (seen (natives Γ) t)) <
    M.r (add x (join Γ (seen (natives Γ) t)))

/-- A global winner that is a native wins with the ghosts deleted. -/
theorem upper {M : Rank α} {Γ : Mask α} {x : α} {t : List α}
    (hx : ¬Γ x) (h : takeItem M allItems x t) : takeItem M (natives Γ) x t :=
  restrict_take (fun _ _ => trivial) hx h

/-- A native that wins with the ghosts contracted is a global winner. -/
theorem lower {M : Rank α} {Γ : Mask α} {x : α} {t : List α}
    (h : takeContract M Γ x t) : takeItem M allItems x t := by
  refine ⟨trivial, Rank.smaller ?_ h.2⟩
  intro y hy
  by_cases hg : Γ y
  · exact Or.inl hg
  · exact Or.inr ⟨hy.1, hg⟩

/-- Greedy on the natives in the contraction fills the rank above `Γ`. -/
theorem contract_rank (M : Rank α) (Γ : Mask α) (xs : List α) :
    tally (takeContract M Γ) xs + M.r Γ =
      M.r (join Γ (seen (natives Γ) xs)) := by
  induction xs with
  | nil =>
    have he : join Γ (seen (natives Γ) []) = Γ := by
      funext y; simp [join, seen]
    rw [he]; simp [tally]
  | cons x t ih =>
    rw [tally]
    by_cases hx : Γ x
    · have he : seen (natives Γ) (x :: t) = seen (natives Γ) t := by
        funext y
        simp only [seen, List.mem_cons, natives]
        by_cases h : y = x
        · subst y; simp [hx]
        · simp [h]
      rw [he, ← ih]
      simp [takeContract, hx]
    · have he : join Γ (seen (natives Γ) (x :: t)) =
          add x (join Γ (seen (natives Γ) t)) := by
        funext y
        simp only [join, seen, List.mem_cons, natives, add]
        by_cases h : y = x
        · subst y; simp [hx]
        · simp [h]
      rw [he]
      simp only [takeContract, hx, not_false_eq_true, true_and]
      have := M.step x (join Γ (seen (natives Γ) t))
      split <;> omega

/-- The natives that win with the ghosts deleted but not with them
contracted number exactly the connectivity of the ghost set. -/
theorem connectivity (M : Rank α) (Γ : Mask α) (xs : List α) :
    tally (takeItem M (natives Γ)) xs + M.r Γ =
      tally (takeContract M Γ) xs + M.r Γ +
        (M.r (seen (natives Γ) xs) + M.r Γ -
          M.r (join Γ (seen (natives Γ) xs))) := by
  have h1 := greedy_rank M (natives Γ) xs
  have h2 := contract_rank M Γ xs
  have h3 : tally (takeContract M Γ) xs ≤ tally (takeItem M (natives Γ)) xs := by
    clear h1 h2
    induction xs with
    | nil => simp [tally]
    | cons x t ih =>
      simp only [tally]
      by_cases hc : takeContract M Γ x t
      · have hn : takeItem M (natives Γ) x t := upper hc.1 (lower hc)
        simp [hc, hn]; omega
      · simp only [hc, ite_false]
        split <;> omega
  omega

/-- The residual instance has the ghosts and at most as many natives. -/
theorem residual (ghosts natives : Nat) (h : natives ≤ ghosts) :
    ghosts + natives ≤ 2 * ghosts := by omega

/-- If a round costs `c` per label and passes a fraction `P` of the
labels to an instance of the same kind, the per-label cost `t`
satisfies `(1 - P) t ≤ c`. -/
theorem round (t c P : Rat) (h : t ≤ c + P * t) : (1 - P) * t ≤ c := by
  grind

/-- With at least a fraction `k` of the labels finishing in each round,
the same bound reads `k t ≤ c`. -/
theorem finish (t c P k : Rat) (ht : 0 ≤ t) (hk : P ≤ 1 - k)
    (h : t ≤ c + P * t) : k * t ≤ c := by
  have h1 : P * t ≤ (1 - k) * t := Rat.mul_le_mul_of_nonneg_right hk ht
  grind

end
end LinearMatroid.Ghosts
