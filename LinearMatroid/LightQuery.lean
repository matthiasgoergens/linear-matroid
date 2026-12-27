import LinearMatroid.TripleTable

/-! Fix a third direction in a rank-three projection.  Among rows
of that direction, the failures form one ordinary table symbol. -/
namespace LinearMatroid.LightQuery
open PairTower TripleTable TableRounds
variable {α β : Type} {M : Rank α} {K U : Mask α} {x z k l : α}

/-- Inside the line through k and x every flat containing k and
avoiding x cuts out the same set. Work modulo K. -/
theorem slice (sub : Sub K U) (avoid : up M U x) (hit : ¬ up M U k)
    (line : ¬ up M (add k (add x K)) l) :
    up M U l ↔ up M (add k K) l := by
  constructor
  · intro h
    have y : up M (add k U) l := by
      have := M.step k (add l U)
      unfold up at *
      rw [commute l k]
      omega
    exact Rank.smaller (fun i a => Or.imp id (sub i) a) y
  · intro h
    apply Classical.byContradiction
    intro no
    have d := outside sub avoid hit no
    have := M.step x (add k K)
    unfold up at *
    rw [commute k x,commute l x] at line
    omega

/-- U = K+i+j where i,j are the query pair. A failed k determines
the entire answer on its z-symbol class (the line condition). -/
theorem sameSymbol (sub : Sub K U) (pairFree : up M U x)
    (storedFree : up M (add k (add z K)) x)
    (fail : ¬ up M U k) (line : ¬ up M (add k (add x K)) l) :
    up M U l ↔ up M (add k (add z K)) l := by
  have self : ¬up M (add k (add z K)) k := by
    have e : add k (add k (add z K)) = add k (add z K) := by funext y; simp [add]
    simp [up,e]
  exact (slice sub pairFree fail line).trans
    (slice (fun _ h => .inr (.inr h)) storedFree self line).symm

/-- At a closest match agreeing through the split date, a later
departure really is the first successful completion. -/
theorem departure {v : α → Nat → β} {q a c : α} {d t : Nat}
    (h : first v q a d) (same : TableSample.agrees v q c t)
    (best : TableRoute.beats v q a c)
    (test : Nat → Prop)
    (rule : ∀ u, t < u → (test u ↔ v q u ≠ v a u)) :
    t < d ∧ test d ∧ ∀ u, t < u → u < d → ¬test u := by
  have lt : t < d := Nat.lt_of_not_ge (fun l => h.1 (best t same d l))
  exact ⟨lt,(rule d lt).mpr h.1, fun u lo hi yes => (rule u lo).mp yes (h.2 u hi)⟩

/-- An unlisted child is no larger than the visible mass whenever
some visible child is strictly larger than it. -/
theorem cap (missing visible chosen : Nat) (le : chosen ≤ visible)
    (large : missing > visible) : chosen < missing := by omega

/-- A pair outside the largest child pays once for its external query
and at most twice in the internal pivot tables. -/
theorem volume (queries pivots : Nat) (pay : pivots ≤ 2*queries) :
    queries + pivots ≤ 3*queries := by omega

end LinearMatroid.LightQuery
