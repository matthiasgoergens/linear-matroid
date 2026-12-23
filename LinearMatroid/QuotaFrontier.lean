import Std

/-! Arithmetic of greedy prefixes for a quotient pair Q, L.

Read the elements from most to least preferred. On each prefix write
q and l for its ranks in Q and L. A step of Q is also a step of L.
Call an L-only step live. For the Higgs lift of index d, the greedy
steps are the Q steps together with the first d live steps.

The inputs here are rank sequences along one order. We assume their
unit-step and quotient inequalities. No representation of a matroid
or assertion of the quotient property for a particular pair is needed. -/

namespace LinearMatroid.QuotaFrontier

/-- Rank formula for the lift, evaluated on a single prefix. -/
def lifted (d q l : Nat) : Nat := min (q+d) l

/-- The number of selected live elements is capped at d. -/
theorem prefix_count (d q l : Nat) (h : q ≤ l) :
    lifted d q l = q + min d (l - q) := by
  unfold lifted
  omega

/-- One step from ranks q,l to q',l'. The old gap counts earlier live steps. -/
theorem step (d : Nat) {q l q' l' : Nat} (h : q ≤ l)
    (hq : q ≤ q') (hl : l' ≤ l+1) (quot : q'+l ≤ q+l') :
    lifted d q' l' = lifted d q l +
      if q' = q+1 ∨ (q' = q ∧ l' = l+1 ∧ l-q < d) then 1 else 0 := by
  unfold lifted
  split <;> omega

/-- The sequences may be extended constantly past the last element. -/
structure PrefixRanks (q l : Nat → Nat) : Prop where
  emptyQ : q 0 = 0
  emptyL : l 0 = 0
  monoQ : ∀ i, q i ≤ q (i+1)
  unitL : ∀ i, l (i+1) ≤ l i + 1
  quotient : ∀ i, q (i+1) + l i ≤ q i + l (i+1)

variable {q l : Nat → Nat}

theorem PrefixRanks.le (r : PrefixRanks q l) (i : Nat) : q i ≤ l i := by
  induction i with
  | zero => simp [r.emptyQ,r.emptyL]
  | succ i ih => have := r.quotient i; omega

theorem greedy_step (r : PrefixRanks q l) (d i : Nat) :
    lifted d (q (i+1)) (l (i+1)) = lifted d (q i) (l i) + 1 ↔
      q (i+1) = q i + 1 ∨
        (q (i+1) = q i ∧ l (i+1) = l i + 1 ∧ l i - q i < d) := by
  rw [step d (r.le i) (r.monoQ i) (r.unitL i) (r.quotient i)]
  split <;> omega

end LinearMatroid.QuotaFrontier
