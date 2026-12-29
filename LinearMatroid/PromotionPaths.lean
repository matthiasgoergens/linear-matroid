import LinearMatroid.HiddenFrame
import LinearMatroid.PairBudget

/-! Propagating the missing coordinate of a mixed basis. -/
namespace LinearMatroid.PromotionPaths
open HiddenFrame Freeze LocalOrder
variable {ι α : Type}

inductive Route (E : ι → ι → Prop) (S : Mask ι) (j : ι) : ι → Prop
  | first {i} : S i → E j i → Route E S j i
  | next {i l} : Route E S j l → S i → E l i → Route E S j i

/-- Off-diagonal entries jump across a whole Q interval. -/
theorem separated {E : ι → ι → Prop} {S : Mask ι} {j i : ι}
    (a b : ι → Nat) (pair : ∀ l, a l < b l)
    (forward : ∀ u v, E u v → b u < a v)
    (r : Route E S j i) : b j < a i := by
  induction r with
  | first _ e => exact forward _ _ e
  | @next i l _ _ e ih => exact Nat.lt_trans ih (Nat.lt_trans (pair l) (forward _ _ e))

/-- If a row is outside a flat but its paired column is in the flat,
some off-diagonal predecessor is outside. Here C is the remainder
of the fundamental circuit after removing that row. -/
theorem escape (M : Rank α) (F C : Mask α) (x : α)
    (items : List α) (full : ∀ z, z ∈ items)
    (uses : Sp M C x) (out : ¬ Sp M F x) :
    ∃ z, C z ∧ ¬ Sp M F z := by
  apply Classical.byContradiction
  intro bad
  have zero (l : List α) : tally (pick M F C) l = 0 := by
    induction l with
    | nil => rfl
    | cons z t ih =>
      have no : ¬ pick M F C z t := by
        intro h
        exact bad ⟨z,h.1,fun hz => Nat.not_lt_of_ge
          (up hz (show Sub F (pool F C t) from fun _ => Or.inl)) h.2⟩
      simp [tally,no,ih]
  have eq := total M F C items
  rw [zero] at eq
  have inc : Sub C (pool F C items) := fun z h => Or.inr ⟨full z,h⟩
  have dep := up uses inc
  have mono := total M (add x F) C items
  rw [show pool (add x F) C items = add x (pool F C items) by
    funext z; unfold pool add; grind] at mono
  unfold Sp at *
  omega

/-- Outside the promoted set only j can escape the mixed basis
with x_j removed. Follow escaping predecessors back to j. -/
theorem propagate (E : ι → ι → Prop) (S out : Mask ι) (j : ι)
    (q : ι → Nat) (earlier : ∀ u v, E u v → q u < q v)
    (unique : ∀ u, out u → ¬ S u → u = j)
    (step : ∀ u, S u → out u → ∃ v, E v u ∧ out v)
    (i : ι) (si : S i) (oi : out i) : Route E S j i := by
  obtain ⟨v,e,h⟩ := step i si oi
  by_cases a : S v
  · have := earlier v i e
    exact .next (propagate E S out j q earlier unique step v a h) si e
  · rw [unique v h a] at e
    exact .first si e
termination_by q i

theorem budget (M : Rank α) (F A B : Mask α)
    (fa : Sub F A) (fb : Sub F B) (xs : List α) :
    PairBudget.diff M B A xs ≤ PairBudget.diff M F A xs :=
  PairBudget.test M F B A fb fa xs xs (fun _ => Iff.rfl)

end LinearMatroid.PromotionPaths
