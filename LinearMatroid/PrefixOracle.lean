import LinearMatroid.ConditionalIntervals

namespace LinearMatroid.PrefixOracle
open Classical Nomination SharedPadding

/-- A transcript can choose the live mask arbitrarily. In particular
it need not be sampled independently of the input. -/
theorem erase {α : Type} (M : Rank α) (A P : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    dist P (takeItem M allItems) xs ≤
      dist P (takeItem M A) xs + 2 * sizeOfMask (outside A) xs := by
  have cnt (ys : List α) :
      dist P (takeItem M allItems) ys + tally (takeItem M allItems) ys ≤
      dist P (takeItem M A) ys + tally (takeItem M A) ys +
        2 * sizeOfMask (outside A) ys := by
    induction ys with
    | nil => simp [dist,tally,sizeOfMask]
    | cons x t ih =>
      have keep (a : A x) (b : takeItem M allItems x t) :=
        restrict_take (fun _ _ => trivial) a b
      simp only [dist,tally,sizeOfMask,outside] at ih ⊢
      grind
  have c := cnt xs
  have bound := pool_bound M (seen A xs) allItems xs full
  rw [greedy_rank,greedy_rank,show seen allItems xs = allItems by
    funext x; simp [seen,full,allItems]] at c
  omega

/-- A prefix query can be localised by a false and a true cut.
No assumptions are needed about the order inside other buckets. -/
theorem localise (f : Nat → Prop) (mono : ∀ i j, i ≤ j → f i → f j)
    (lo hi first : Nat) (left : ¬f lo) (right : f hi)
    (hit : f first) (minimal : ∀ j, f j → first ≤ j) :
    lo < first ∧ first ≤ hi := by
  refine ⟨?_,minimal hi right⟩
  exact Nat.lt_of_not_ge (fun h => left (mono first lo h hit))

/-- Sum of the sizes of all sublists on a median search path. -/
inductive Path : Nat → Nat → Prop
  | done : Path 0 0
  | step {n m c : Nat} (half : 2*m ≤ n) (next : Path m c) : Path n (n+c)

theorem pathCost {n c : Nat} (h : Path n c) : c ≤ 2*n := by
  induction h <;> omega

/-- The lower bound uses internal comparisons only up to the
first oracle touch of the target copy. -/
theorem copies (opt paid fallback hits count : Rat)
    (rate : 0 ≤ opt) (bound : hits ≤ count)
    (restart : fallback ≤ hits * opt)
    (direct : count * opt ≤ paid + fallback) :
    (count - hits) * opt ≤ paid ∧ 0 ≤ (count - hits) * opt := by
  have := Rat.mul_nonneg (show 0 ≤ count - hits by grind) rate
  grind

/-- With 32 packets per query and error tolerance one eighth,
even charging every first touch as wholly wrong leaves a gap.
Costs are normalised by the total number of labels. -/
theorem padded (errors touches priced : Rat)
    (loss : 8 * errors ≤ 1) (hits : 72 * touches ≤ 1)
    (record : (1735/10000 : Rat) * 64 ≤ 72 * (errors + touches + priced)) :
    1 ≤ 66 * priced := by grind

end LinearMatroid.PrefixOracle
