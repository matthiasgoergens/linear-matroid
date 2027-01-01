import LinearMatroid.ActiveSpan

/-! Passing an exchange through a contracted local basis. -/
namespace LinearMatroid.IntervalPrices
open ActiveSpan

/-- c counts global winners in J outside the local basis. The tight row
contains a of those and w local winners that also win globally. -/
theorem common (c a w i f : Nat) (cap : c ≤ i) (part : a ≤ c)
    (localCap : w + i ≤ f) (tight : a + w = f) :
    a = c ∧ c = i := by omega

variable {α : Type} (r : Cost α)

/-- A spanning relation persists in a larger context. -/
theorem extend {a b x : S α} (ab : inc a b)
    (dep : r.r (join a x) ≤ r.r a) : r.r (join b x) ≤ r.r b := by
  have := r.dim a b x ab
  omega

/-- I is the contracted set, D is W minus the expensive source b.
C consists of the common winners. T is the rest of the circuit apart
from b and the loser y. Global exchange makes b spanned by T and y.
If all C have arrived before b then I and D span C. -/
theorem transfer {I D C T b y : S α}
    (cheap : r.r (join (join I D) C) ≤ r.r (join I D))
    (support : inc T (join C D))
    (exchange : r.r (join (join T y) b) ≤ r.r (join T y))
    (full : r.r (join I D) < r.r (join (join I D) b)) :
    r.r (join I D) < r.r (join (join I D) y) := by
  let A := join I D
  let B := join (join A y) C
  have one : r.r B ≤ r.r (join A y) :=
    extend r (fun _ h => Or.inl h) cheap
  have two : inc (join T y) B := by
    rintro i (h|h)
    · rcases support i h with e|e
      · exact Or.inr e
      · exact Or.inl (Or.inl (Or.inr e))
    · exact Or.inl (Or.inr h)
  have three := extend r two exchange
  have four : inc (join A b) (join B b) := by
    rintro i (h|h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
  exact Nat.lt_of_lt_of_le full (Nat.le_trans (r.mono four) (Nat.le_trans three one))

/-- A loser spanned by cheaper row winners cannot be a local winner
when the entire row is in the upper set. -/
theorem reject {I earlier winners y : S α}
    (pre : inc winners (join I earlier))
    (dep : r.r (join winners y) ≤ r.r winners) :
    r.r (join (join I earlier) y) ≤ r.r (join I earlier) :=
  extend r pre dep

end LinearMatroid.IntervalPrices
