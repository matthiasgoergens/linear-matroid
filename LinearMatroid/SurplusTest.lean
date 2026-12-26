import LinearMatroid.PrefixPivot

/-! Vary the outsiders. The row scan omits the late basis labels
while the column scan retains them. Charge only late winners. -/
namespace LinearMatroid.SurplusTest
open Classical MarkSpan
noncomputable section
variable {α β γ : Type} {A B R : Rank α} {K L J : Mask α}

def errors (A B : Rank α) (K L : Mask α) :=
  tally (fun x t => K x ∧ ¬(takeItem A K x t ↔ takeItem B L x t))

def extra (A : Rank α) (K L : Mask α) :=
  tally (fun x t => ¬ K x ∧ takeItem A L x t)

/-- The full scan includes K. Every left win, and every extra
winner, is paid by the two rank gaps and the extra labels. -/
theorem count (da : Dominates R A) (db : Dominates R B)
    (kl : Sub K L) (l : List α) :
    errors A B K L l + 2 * tally (takeItem A L) l + tally (takeItem B L) l ≤
      2 * tally (takeItem R L) l + extra A K L l + tally (takeItem A K) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have inc {M : Rank α} (dom : Dominates R M) (a : takeItem M L x t) :
        takeItem R L x t := by
      have := dom (seen L t) (add x (seen L t)) (fun _ => Or.inr)
      exact ⟨a.1,by have := a.2; omega⟩
    have := inc da
    have := inc db
    have := fun hx => @restrict_take α A K L x t kl hx
    simp only [errors,extra,tally] at *
    grind

theorem fewer (jl : Sub J L) (outside : ∀ x, L x → ¬ K x → J x)
    (A : Rank α) (l : List α) :
    extra A K L l ≤ extra A K J l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have a (h : ¬ K x ∧ takeItem A L x t) : ¬ K x ∧ takeItem A J x t :=
      ⟨h.1,restrict_take jl (outside x h.2.1 h.1) h.2⟩
    simp only [extra,tally] at *
    grind

theorem cost (da : Dominates R A) (db : Dominates R B)
    (kl : Sub K L) (jl : Sub J L) (outside : ∀ x, L x → ¬ K x → J x)
    (l : List α) (full : ∀ x, x ∈ l) (span : A.r (seen K l) = A.r allItems)
    (same : A.r allItems = B.r allItems) :
    errors A B K L l ≤
      2 * (R.r allItems - A.r allItems) + extra A K J l := by
  have c := count da db kl l
  rw [greedy_rank,greedy_rank,greedy_rank,greedy_rank] at c
  have := fewer jl outside A l
  have := db (seen L l) allItems (fun _ _ => trivial)
  have := HiddenHierarchy.mono A l full
    (show Sub (seen K l) (seen L l) from fun x h => ⟨h.1,kl x h.2⟩)
  have := HiddenHierarchy.mono R l full
    (show Sub (seen L l) allItems from fun _ _ => trivial)
  omega

theorem batch (da : Dominates R A) (db : Dominates R B)
    (same : A.r allItems = B.r allItems)
    (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (late : Nat)
    (run : ∀ D, ∃ K L J l, Sub K L ∧ Sub J L ∧
      (∀ x, L x → ¬ K x → J x) ∧ (∀ x, x ∈ l) ∧
      A.r (seen K l) = A.r allItems ∧ extra A K J l ≤ late ∧
      BatchCells.bill test bs D ≤ errors A B K L l) :
    bs.length ≤ 4 * (R.r allItems - A.r allItems) + 2 * late := by
  rw [show 4 = 2*2 from rfl, Nat.mul_assoc, ← Nat.mul_add]
  apply BatchCells.bound test cs bs coins good
  intro D
  obtain ⟨K,L,J,l,kl,jl,o,f,s,e,h⟩ := run D
  have := cost da db kl jl o l f s same
  omega

end
end LinearMatroid.SurplusTest
