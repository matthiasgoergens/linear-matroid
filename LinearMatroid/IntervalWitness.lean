import LinearMatroid.CountCover

/-! A critical pair for a submodular query with interval-valued keys.
Even fixing all other keys leaves two different answers. -/
namespace LinearMatroid.IntervalWitness
open CountCover CountRepair
variable {α : Type}

/-- Scan the open predecessors in increasing upper endpoint order.
A strict net change contains a strict one-step change. -/
theorem step (f : Poly α) (x : α) (A : Mask α) (xs : List α)
    (drop : inc f x (xs.foldl (fun S i => add i S) A) < inc f x A) :
    ∃ pre y post, xs = pre ++ y :: post ∧
      let S := pre.foldl (fun S i => add i S) A
      inc f x (add y S) < inc f x S := by
  induction xs generalizing A with
  | nil => simp at drop
  | cons y ys ih =>
    by_cases h : inc f x (add y A) < inc f x A
    · exact ⟨[],y,ys,rfl,h⟩
    simp only [List.foldl_cons] at drop
    obtain ⟨pre,z,post,eq,u⟩ := ih (add y A) (by omega)
    exact ⟨y::pre,z,post,by simp [eq],u⟩

/-- S consists of the forced prefix plus open predecessors ending
before y. P is the whole earlier scan without y. Early and late
are the two actual predecessor sets obtained by moving y while x
is placed at the left edge of its interval. -/
theorem witness (f : Poly α) (x y : α) (S P early late : Mask α)
    (off : ¬ late y) (yp : ¬ P y)
    (ep : Sub early P) (sl : Sub (add x S) late)
    (flat : inc f y S = inc f y P)
    (drop : inc f x (add y S) < inc f x S) :
    inc f y late < inc f y early := by
  have a := dr f y ep yp
  have b := dr f y sl off
  have m (i : α) (U : Mask α) := f.mono U (add i U) (fun _ h => Or.inr h)
  have := m y S
  have := m x S
  have := m x (add y S)
  have := m y (add x S)
  have eq : add y (add x S) = add x (add y S) := by
    funext z; simp only [add, or_left_comm]
  unfold inc at *
  simp only [eq] at *
  omega

/-- For the first strict drop, the earlier maximum marginals can
all be achieved at once. Moving an open predecessor to the end of
this prefix preserves its marginal because the other increments
cannot increase beyond their maxima. -/
theorem unchanged (last old restLast restOld : Nat)
    (sums : last + restLast = old + restOld)
    (one : last ≤ old) (others : restLast ≤ restOld) :
    last = old := by omega

/-- Posterior progress for one median probe. A true
requirement is discharged on success. On failure the event of
a disjoint requirement is ruled out. Counts use a common denominator. -/
theorem probe (total strong weak fail solved : Nat)
    (a : total ≤ 12 * strong) (b : total ≤ 12 * weak)
    (c : weak ≤ solved + fail) :
    total ≤ 12 * solved + 12 * fail ∧ total ≤ 12 * strong := by omega

end LinearMatroid.IntervalWitness
