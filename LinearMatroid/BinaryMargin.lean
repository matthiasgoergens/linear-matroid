import Std

/-! Stability of adaptive forcing against fixed endpoint targets. -/
namespace LinearMatroid.BinaryMargin

/-- One key at a time. Potential is distance of the current greedy
counts from fixed binary targets on remaining keys. d counts the
copies contrary to the chosen endpoint in the current minor. -/
inductive Run (q gap : Nat) : Nat → Nat → Nat → Prop
  | stop (p : Nat) : Run q gap p p 0
  | same {p rest next final mistakes d : Nat}
      (split : p = rest+d) (spill : next ≤ rest+d)
      (tail : Run q gap next final mistakes) :
      Run q gap p final mistakes
  | opposite {p rest next final mistakes d : Nat}
      (split : p+d = rest+q) (spill : next ≤ rest+d)
      (margin : 2*d+gap ≤ q)
      (tail : Run q gap next final mistakes) :
      Run q gap p final (mistakes+1)

theorem budget {q gap start final mistakes : Nat}
    (run : Run q gap start final mistakes) :
    final + mistakes*gap ≤ start := by
  induction run with
  | stop => simp
  | same => omega
  | opposite =>
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem robust {q gap start final mistakes error : Nat}
    (run : Run q gap start final mistakes)
    (triangle : error ≤ start + q*mistakes) :
    gap*error + q*final ≤ (gap+q)*start := by
  have h := Nat.mul_le_mul_left q (budget run)
  have t := Nat.mul_le_mul_left gap triangle
  grind

/-- When initial error is below the margin, the budget cannot
pay for even one mistaken commitment. -/
theorem exact {q gap start final mistakes : Nat}
    (run : Run q gap start final mistakes) (small : start < gap) :
    mistakes = 0 := by
  have bound := budget run
  apply Nat.eq_zero_of_not_pos
  intro h
  have step := Nat.le_mul_of_pos_left gap h
  omega

end LinearMatroid.BinaryMargin
