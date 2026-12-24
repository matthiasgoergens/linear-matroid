import Std

/-! Double all slacks to avoid fractions. The middle term in each
minimum is twice the lift plus the number of split pairs. -/
namespace LinearMatroid.SlackPairs

def slack (n k a s : Nat) := min a (min (n-a) (2*k+s))

theorem barrier (n k c d r sc sd sr : Nat) (cd : c ≤ r) (rd : r ≤ d)
    (dn : d ≤ n) (cs : sc ≤ c) (ds : sd ≤ n-d)
    (big : 4*k ≤ n) (lc : sr ≤ sc + (r-c))
    (ld : sr ≤ sd + (d-r)) (split : sr ≤ sc + sd + 1)
    (gain : slack n k c sc + slack n k d sd < slack n k r sr) :
    2*k < d-c ∧ slack n k r sr ≤ slack n k c sc + slack n k d sd + 2*k + 1 ∧
      (n < 2*(d-c) ∨ slack n k r sr ≤ slack n k c sc + slack n k d sd + 1) := by
  unfold slack at *
  omega

/-- For a pair with endpoints in C, A = D minus C, or outside D,
only a cut between two endpoints in A can add a new split. -/
theorem pair (c d r : Nat) (cr : c ≤ r) (rd : r ≤ d) (two : d ≤ 2) :
    (if r = 1 then 1 else 0) ≤
      (if c = 1 then 1 else 0) + (if d = 1 then 1 else 0) +
      (if c = 0 ∧ d = 2 ∧ r = 1 then 1 else 0 : Nat) := by
  split <;> split <;> split <;> split <;> omega

end LinearMatroid.SlackPairs
