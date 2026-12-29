import LinearMatroid.ReserveSplit

/-! Prediction after diverting outsiders to one bucket each. -/
namespace LinearMatroid.ReserveBuckets
open Classical LocalOrder Freeze
variable {α : Type}

/-- An early outsider still wins after deleting the late ones. -/
theorem earlyWin (M : Rank α) (keep context : Mask α) (x : α) (t : List α)
    (kept : keep x) (small : Sub (seen keep t) context)
    (win : M.r context < M.r (add x context)) : takeItem M keep x t :=
  ⟨kept,Rank.smaller small win⟩

/-- The context for a late outsider is already present in the
contraction scan. -/
theorem lateLoss (M : Rank α) (A context : Mask α) (x : α) (t : List α)
    (big : Sub context (pool (fun y => ¬ A y) A t))
    (loss : M.r (add x context) ≤ M.r context) : ¬ lower M A x t :=
  fun h => Nat.not_lt_of_ge loss (Rank.smaller big h.2)

/-- A is everything outside the tested set J. The restriction to keep
deletes J and the late outsiders. Every actual winner absent from its
optimum lies outside the common contraction optimum. -/
theorem predict (M : Rank α) (A keep : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (safe : ∀ x t, (x::t).IsSuffix xs → lower M A x t → keep x) :
    tally (fun x t => takeItem M allItems x t ∧ ¬takeItem M keep x t) xs ≤
      M.r (fun x => ¬ A x) := by
  let B : Mask α := fun x => ¬ A x
  have a := total M B A xs
  have b := greedy_rank M allItems xs
  rw [show pool B A xs = allItems by
    funext x; simp [pool,B,seen,full,allItems,Classical.or_iff_not_imp_left]] at a
  rw [show seen allItems xs = allItems by funext x; simp [seen,full,allItems]] at b
  change M.r B + tally (lower M A) xs = M.r allItems at a
  suffices tally (fun x t => takeItem M allItems x t ∧ ¬takeItem M keep x t) xs +
      tally (lower M A) xs ≤ tally (takeItem M allItems) xs by
    change _ ≤ M.r B
    omega
  clear a b full
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have h := ih (fun y u hu => safe y u (by
      obtain ⟨p,hp⟩ := hu
      exact ⟨x::p,by simp [hp]⟩))
    have inc : lower M A x t → takeItem M allItems x t ∧ takeItem M keep x t := by
      intro lo
      have w := (sandwich M A x t lo.1).1 lo
      exact ⟨w,restrict_take (fun _ _ => trivial) (safe x t ⟨[],rfl⟩ lo) w⟩
    simp only [tally]
    grind

/-- Track the rank contributed by J over the growing prefix.
Every excess outsider in a bucket spends one unit of this rank. -/
theorem spend (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (J P Q : Mask α) (sub : Sub P Q) (outsiders anchors : Nat)
    (free : M.r P + outsiders ≤ M.r Q)
    (span : M.r (join P J) + anchors ≥ M.r (join Q J)) :
    (outsiders - anchors) + (M.r (join Q J) - M.r Q) ≤ M.r (join P J) - M.r P := by
  have d := dr M xs full sub J
  have a := total M Q J xs
  rw [show pool Q J xs = join Q J by funext x; simp [pool,seen,join,full]] at a
  omega

end LinearMatroid.ReserveBuckets

namespace LinearMatroid.ReserveBuckets

/-- Removing the exclusive parts in a slice leaves two bases
of the shared rank. -/
theorem slice {a b r : Nat} (ar : a ≤ r) (br : b ≤ r) (s : r ≤ a+b) :
    a - (r-b) = a+b-r ∧ b - (r-a) = a+b-r ∧
    r = (r-b) + (r-a) + (a+b-r) := by omega

/-- Compare all three parameters from the two witness scenarios. -/
theorem bounds {j gap h f g a b c e : Nat}
    (pack : j ≤ gap) (assign : gap ≤ f+g) (fw : f ≤ j) (gl : g ≤ j)
    (minor : h ≤ gap) (extend : gap ≤ a+b)
    (win : a ≤ c) (loss : b ≤ e) (cost : c+e = 2*h) :
    j ≤ gap ∧ gap ≤ 2*j ∧ h ≤ gap ∧ gap ≤ 2*h := by omega

end LinearMatroid.ReserveBuckets
