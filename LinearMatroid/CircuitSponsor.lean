import LinearMatroid.DoublePivot

/-! Bounded groups of rows. Each covered point has a small support whose
removal lowers the capacity of any set containing that point. -/
namespace LinearMatroid.CircuitSponsor
open Classical PairCert CountRepair
noncomputable section
variable {α : Type}

theorem budget (E : Ground α) (f g : Poly α) (k : Nat)
    (h : ∀ A, g.f A ≤ f.f A + k) (X : Mask α) :
    liftRank g id E.xs X ≤ liftRank f id E.xs X + k := by
  let A := opt f id E.xs X
  have t := upper g id E.xs X A
  have := h A
  change _ ≤ fee f id E.xs X A + k
  unfold fee at *
  omega

def Covered (E : Ground α) (f : Poly α) (U : Mask α) :=
  ∀ x, U x → ∃ C : Mask α, C x ∧ Sub C U ∧
    ∀ X : Mask α, X x → f.f (fun i => X i ∧ ¬ C i) + card E C ≤ f.f X

theorem peel (E : Ground α) (f : Poly α) (U : Mask α) (h : Covered E f U)
    (X : Mask α) :
    f.f (fun i => X i ∧ ¬ U i) + card E (fun i => X i ∧ U i) ≤ f.f X := by
  by_cases hit : ∃ x, X x ∧ U x
  · obtain ⟨x,hx,hu⟩ := hit
    obtain ⟨C,hc,sub,drop⟩ := h x hu
    let Y : Mask α := fun i => X i ∧ ¬ C i
    have lt : card E Y < card E X := by
      apply strict E (fun i p => p.1)
      intro eq
      exact (show Y x from eq.symm ▸ hx).2 hc
    have ih := peel E f U h Y
    have eq : (fun i => Y i ∧ ¬ U i) = (fun i => X i ∧ ¬ U i) := by
      funext i
      have := sub i
      unfold Y
      apply propext
      grind
    rw [eq] at ih
    have c : card E (fun i => X i ∧ U i) ≤ card E (fun i => Y i ∧ U i) + card E C := by
      unfold card sizeOfMask Y
      induction E.xs with
      | nil => simp [tally]
      | cons i xs prev => simp only [tally]; grind
    have d : f.f Y + card E C ≤ f.f X := drop X hx
    omega
  · have z : card E (fun i => X i ∧ U i) = 0 := by
      unfold card sizeOfMask
      induction E.xs with
      | nil => simp [tally]
      | cons i xs prev => simp only [tally]; grind
    rw [z,Nat.add_zero]
    exact f.mono _ _ (fun _ p => p.1)
termination_by card E X

/-- A common perturbation of the capacity is paid once for the union. -/
theorem robust (E : Ground α) (f g : Poly α) (B U : Mask α) (d : Nat)
    (sub : Sub U B) (h : Covered E g U)
    (lo : ∀ X, f.f X ≤ g.f X) (hi : ∀ X, g.f X ≤ f.f X + d) :
    liftRank f id E.xs (fun i => B i ∧ ¬ U i) + card E U ≤
      liftRank f id E.xs B + d := by
  apply DoublePivot.misses E f B U d _ sub
  intro X
  exact Nat.le_trans (Nat.add_le_add (lo _) (Nat.le_refl _))
    (Nat.le_trans (peel E g U h X) (hi X))

end
end LinearMatroid.CircuitSponsor
