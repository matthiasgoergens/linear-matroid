import LinearMatroid.GridPins

/-! Deleting omissions from a sequence of slices. -/
namespace LinearMatroid.GridOmission
open Freeze
variable {α : Type}

/-- A ⊆ B are surviving and original earlier labels. The increase
on a subtest Y is no larger than on the full surviving bucket I. -/
theorem growth (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (A B Y I : Mask α) (prev : Sub A B) (part : Sub Y I) :
    M.r (join A Y) + M.r (join B I) ≤
    M.r (join B Y) + M.r (join A I) := by
  have h := dr M xs full
    (show Sub (join A Y) (join B Y) from fun i hi => Or.imp (prev i) id hi) I
  have simpJoin (X : Mask α) : join (join X Y) I = join X I := by
    funext i
    have := part i
    simp only [join]
    grind
  rw [simpJoin, simpJoin] at h
  omega

/-- Original total r falls by d. Restricting the individual old
slices instead loses b ranks. Growth of each test sums to at most b-d. -/
theorem transfer (r d b m old newTest : Nat)
    (small : b ≤ m)
    (growth : newTest+d ≤ old+b) (cap : newTest+d ≤ r) :
    r-old ≤ (r-d-newTest)+m := by omega

/-- The rank excess of the retained auxiliary problem bounds the
true aggregate deficit up to at most the number of omissions. -/
theorem excess (r rho n d b m y z old newTest : Rat)
    (bal : r = rho*n) (range : 0 ≤ rho)
    (small : b ≤ m) (gone : y ≤ z+m)
    (growth : newTest+d ≤ old+b) :
    rho*y-old ≤ (r-d-newTest) - rho*(n-m-z) + m := by
  have := Rat.mul_le_mul_of_nonneg_left gone range
  grind

theorem survivors (r rho n m w : Rat) (bal : r = rho*n) :
    r-w-rho*(n-m) = rho*m-w := by grind

end LinearMatroid.GridOmission
