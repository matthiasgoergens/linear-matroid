import Std

/-! Disjointness switches and advice-free trimming of eligibility lists. -/
namespace LinearMatroid.SwitchLists

/-- The row and column both avoid i. If their union covers the
other coordinates and the sets are disjoint, the column is forced. -/
theorem forced {α : Type} (i : α) (A B : α → Prop)
    (avoid : ¬ B i) (disjoint : ∀ x, A x → ¬ B x)
    (cover : ∀ x, x ≠ i → A x ∨ B x) :
    B = fun x => x ≠ i ∧ ¬ A x := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨fun e => avoid (e ▸ h), fun a => disjoint x a h⟩
  · intro h
    exact (cover x h.1).resolve_left h.2

/-- An inversion between the two shores cannot use either
unaffected endpoint. -/
theorem witness (i : Nat) (A B : Nat → Prop) (a b : Nat)
    (left : A i → a < b) (right : B i → a < b)
    (inv : b < a) : ¬ A i ∧ ¬ B i := by grind

/-- Among s^2 ordered cross-pairs of switched endpoints at least
s(s-1)/2 are inverted. A quarter of the pairs miss another fixed
coordinate. For s ≥ 4 at least an eighth still witnesses it. -/
theorem discovery (s total bad good : Nat) (size : 4 ≤ s)
    (early : s*s ≤ 2*total+s) (few : 4*bad ≤ s*s)
    (keep : total ≤ bad+good) : s*s ≤ 8*good := by
  have := Nat.mul_le_mul_right s size
  grind

/-- An assignment whose missing edges touch at most e jobs
can be recovered by adding their missing edges. Both answers
contain the optimum after the affected jobs are removed. -/
theorem lost (common full trimmed e : Nat)
    (rise : full ≤ common+e) (shared : common ≤ trimmed) :
    full - trimmed ≤ e := by omega

/-- Summing the two one-sided losses, even if trimming loses rank. -/
theorem errors (a b common e : Nat)
    (left : a ≤ common+e) (right : b ≤ common+e) :
    a + b - 2*common ≤ 2*e := by omega

/-- If the private item i was displaced by x, all cheaper neighbours
and all dearer adjacent private items lie in the changed submatrix. -/
theorem shortlist (rowBefore colBefore r c tr tc : Nat)
    (row : rowBefore < r) (col : colBefore < c)
    (small : r ≤ tr ∨ c ≤ tc) :
    rowBefore < tr ∨ colBefore < tc := by omega

end LinearMatroid.SwitchLists
