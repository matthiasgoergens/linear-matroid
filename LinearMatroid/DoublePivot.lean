import LinearMatroid.CountRepair
import LinearMatroid.PivotCut

/-! Two nominations per sample bit by lifting a varying polymatroid.
The crossing inequality is oriented from old to new capacities. -/
namespace LinearMatroid.DoublePivot
open Classical CountRepair PairCert
noncomputable section
variable {α : Type}

def grows (f g : Poly α) :=
  ∀ A B, g.f (fun i => A i ∧ B i) + f.f (fun i => A i ∨ B i) ≤ f.f A + g.f B

theorem lift (E : Ground α) (f g : Poly α) (h : grows f g)
    (X Y : Mask α) :
    liftRank g id E.xs (fun i => X i ∧ Y i) +
      liftRank f id E.xs (fun i => X i ∨ Y i) ≤
      liftRank f id E.xs X + liftRank g id E.xs Y := by
  let A := opt f id E.xs X
  let B := opt g id E.xs Y
  have lo := upper g id E.xs (fun i => X i ∧ Y i) (fun i => A i ∧ B i)
  have hi := upper f id E.xs (fun i => X i ∨ Y i) (fun i => A i ∨ B i)
  have u := h A B
  have v := cross id E.xs X Y A B
  change _ ≤ fee f id E.xs X A + fee g id E.xs Y B
  unfold fee at lo hi ⊢
  omega

theorem persist (E : Ground α) (f g : Poly α) (h : grows f g)
    (X : Mask α) (x : α)
    (p : liftRank f id E.xs X < liftRank f id E.xs (add x X)) :
    liftRank g id E.xs X < liftRank g id E.xs (add x X) := by
  have l := lift E f g h X (add x X)
  have a : (fun i => X i ∧ add x X i) = X := by funext i; unfold add; apply propext; grind
  have b : (fun i => X i ∨ add x X i) = add x X := by
    funext i; unfold add; apply propext; grind
  rw [a,b] at l
  omega

theorem budget (E : Ground α) (f g : Poly α) (h : ∀ A, g.f A ≤ f.f A + 2)
    (X : Mask α) :
    liftRank g id E.xs X ≤ liftRank f id E.xs X + 2 := by
  let A := opt f id E.xs X
  have t := upper g id E.xs X A
  have := h A
  change _ ≤ fee f id E.xs X A + 2
  unfold fee at *
  omega

/-- Intersect an optimal deficiency witness with the complement of U.
Only the part T inside U can cost anything. -/
theorem misses (E : Ground α) (f : Poly α) (B U : Mask α) (d : Nat)
    (separate : ∀ X, f.f (fun i => X i ∧ ¬ U i) +
      card E (fun i => X i ∧ U i) ≤ f.f X + d)
    (sub : Sub U B) :
    liftRank f id E.xs (fun i => B i ∧ ¬ U i) + card E U ≤
      liftRank f id E.xs B + d := by
  let X := opt f id E.xs B
  have v := upper f id E.xs (fun i => B i ∧ ¬ U i) (fun i => X i ∧ ¬ U i)
  have h := separate X
  have c : sizeOfMask (outside id (fun i => B i ∧ ¬ U i) (fun i => X i ∧ ¬ U i)) E.xs +
      card E U = sizeOfMask (outside id B X) E.xs + card E (fun i => X i ∧ U i) := by
    unfold card sizeOfMask outside
    induction E.xs with
    | nil => simp [tally]
    | cons i xs ih =>
      have := sub i
      simp only [tally,id_eq] at *
      grind
  change _ ≤ fee f id E.xs B X + d
  unfold fee at v ⊢
  omega

end
end LinearMatroid.DoublePivot
