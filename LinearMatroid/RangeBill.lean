import Std

/-! Local comparison accounting for delayed conditional solves.
At threshold t, w counts the input volume of solves of size ≥ 4t.
d charges the loss of range at merges of incoming range ≥ t. -/
namespace LinearMatroid.RangeBill

inductive Run (t : Nat) : Nat → Nat → Nat → Nat → Prop where
  | leaf (r m : Nat) (cap : m ≤ r) : Run t r m 0 0
  | merge {a b i j u v p q : Nat} (r m w : Nat)
      (left : Run t a i u p) (right : Run t b j v q)
      (triangle : r ≤ a+b) (cap : m ≤ 2*r)
      (action : (w = 0 ∧ m ≤ i+j) ∨
                (w = i+j ∧ 4*t ≤ i+j ∧ 2*m ≤ i+j)) :
      Run t r m (u+v+w) (p+q+(if t ≤ a+b then a+b-r else 0))

theorem reserve {t r m w d : Nat} (tree : Run t r m w d) :
    m ≤ 2*r ∧ (w ≤ 8*d ∨ w + 2*m + 8*t ≤ 8*d + 8*r) := by
  induction tree with
  | leaf => omega
  | merge r m w left right triangle cap action l h =>
    refine ⟨cap,?_⟩
    split <;> omega

theorem tail {t m w d : Nat} (tree : Run t 0 m w d) : w ≤ 8*d := by
  have := reserve tree
  omega

end LinearMatroid.RangeBill
