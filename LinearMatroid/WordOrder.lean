import LinearMatroid.SplitCode

namespace LinearMatroid.SplitCode

/-- Within a common prefix, the zero side of the next split is
downward closed in the order of the base-four keys. -/
theorem bitOrder {n d : Nat} {a b : List Bool} (pos : 0 < n)
    (len : a.length = b.length) (lt : d < a.length)
    (same : a.take d = b.take d) (le : suffix n a ≤ suffix n b)
    (late : b.getD d false = false) : a.getD d false = false := by
  induction d generalizing a b with
  | zero =>
    cases a with
    | nil => simp at lt
    | cons x a =>
      cases b with
      | nil => simp at len
      | cons y b =>
        simp at late
        subst y
        simp only [List.length_cons, Nat.succ.injEq] at len
        cases x with
        | false => rfl
        | true =>
          have := span n b
          simp [suffix, len] at le
          omega
  | succ d ih =>
    cases a with
    | nil => simp at lt
    | cons x a =>
      cases b with
      | nil => simp at len
      | cons y b =>
        simp only [List.take_succ_cons, List.cons.injEq] at same
        obtain ⟨rfl, pref⟩ := same
        simp only [List.length_cons, Nat.succ.injEq] at len
        simp only [suffix, len, Nat.add_le_add_iff_left] at le
        exact ih len (by simpa using lt) pref le late

end LinearMatroid.SplitCode
