import LinearMatroid.Cover

/-! Accounting for the reduction to highly connected minors. -/
namespace LinearMatroid

/-- The split loss is the connectivity. If both sides are contracted
in the other child, their ranks sum to the parent rank minus the loss. -/
theorem split_loss {r a b : Nat} (ra : a ≤ r) (rb : b ≤ r) (sub : r ≤ a+b) :
    (r-b) + (r-a) + (a+b-r) = r := by omega

/-- A small side of a separation contains a circuit or cocircuit.
Here aStar is the dual rank on that side. -/
theorem small_side {s a aStar l : Nat} (dual : a + aStar = s + l)
    (sep : l < s) : a < s ∨ aStar < s := by omega

/-- Children of a large split each start at size at least L. A unary
step removes one item without losing any additional certificate. Indices
are original size, binary split count, and total number missed. -/
inductive Pass (k L : Nat) : Nat → Nat → Nat → Prop where
  | exactPass (n) : Pass k L n 0 0
  | peel {n s d} : Pass k L n s d → Pass k L (n+1) s d
  | split {a b s t d e l} : L ≤ a → L ≤ b → l ≤ k →
      Pass k L a s d → Pass k L b t e →
      Pass k L (a+b) (s+t+1) (d+e+l)

theorem pass_cost {k L n s d : Nat} (p : Pass k L n s d) :
    L*s + min L n ≤ n ∧ d ≤ k*s := by
  induction p with
  | exactPass => simp; omega
  | peel _ ih => omega
  | split _ _ _ _ _ i j =>
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem pass_quarter {k n s d : Nat} (p : Pass k (4*k) n s d) :
    4*d ≤ n := by
  obtain ⟨hs,hd⟩ := pass_cost p
  rw [Nat.mul_assoc] at hs
  omega

theorem both_passes {k n s t d e : Nat} (p : Pass k (4*k) n s d)
    (q : Pass k (4*k) n t e) : 2*(d+e) ≤ n := by
  have := pass_quarter p
  have := pass_quarter q
  omega

/-- In a quotient, every greedy rank jump also occurs in the lift.
The premise is the rank-difference form of the quotient property. -/
theorem quotient_take {α : Type} {P Q : Rank α}
    (lift : ∀ x A, Q.r (add x A) + P.r A ≤ P.r (add x A) + Q.r A)
    {x : α} {A : Mask α} {t : List α}
    (h : takeItem Q A x t) : takeItem P A x t := by
  refine ⟨h.1, ?_⟩
  have := lift x (seen A t)
  have := h.2
  omega

end LinearMatroid
