import Std

namespace LinearMatroid.BinaryPadding

/-- A cut either splits many core pairs, has many padding rows
opposite many columns (or vice versa), or has many whole core
pairs on both sides. r is the number of labels of each type. -/
theorem cut (t k r m rows cols p q inside outside split : Nat)
    (total : r = t+k) (pad : 8*k ≤ r)
    (side : m ≤ r) (size : m = rows+cols)
    (pr : p ≤ rows) (pc : q ≤ cols)
    (parts : m = p+q+2*inside+split)
    (pairs : t = inside+outside+split) :
    m ≤ 8*split ∨
    (m ≤ 8*p ∧ m ≤ 8*(r-cols)) ∨
    (m ≤ 8*q ∧ m ≤ 8*(r-rows)) ∨
    (m ≤ 4*inside ∧ m ≤ 4*outside) := by omega

/-- At the index of the h-th inside pair either h outside indices
follow, or h outside indices precede the remaining inside pairs. -/
theorem separate (a b h prior : Nat) (ha : 2*h ≤ a) (hb : 2*h ≤ b)
    (hp : prior ≤ b) :
    h ≤ b-prior ∨ (h ≤ prior ∧ h ≤ a-h+1) := by omega

/-- Counting low-rank squares via pairs of factors. -/
theorem factors (h d : Nat) (small : 4*d ≤ h) :
    (2^(h*d) * 2^(d*h) : Nat) * 2^(h*h/2) ≤ 2^(h*h) := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left h small
  rw [Nat.mul_left_comm h 4 d] at this
  rw [Nat.mul_comm d h]
  omega

/-- At least t minus the number of boundaries many adjacent pairs
remain entirely in one cell. -/
theorem touched (t k c broken active : Nat) (budget : broken+1 ≤ c)
    (pairs : 2*(t-broken) ≤ active) :
    2*(t+k) + 2 ≤ active + 2*k + 2*c := by omega

/-- For exact small cuts it suffices to get full row rank in
both directions against the padding labels on the other side. -/
theorem smallCut (rows cols k l r : Nat) (size : 4*(rows+cols) ≤ k)
    (left : 2*rows ≤ k → rows ≤ l)
    (right : 2*cols ≤ k → cols ≤ r) : rows+cols ≤ l+r := by
  have := left (by omega)
  have := right (by omega)
  omega

end LinearMatroid.BinaryPadding
