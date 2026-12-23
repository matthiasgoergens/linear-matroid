import LinearMatroid.TwoCore

namespace LinearMatroid.Two

/-- Tree constructors plus label occurrences, including empty operations. -/
def mass : Tree → Nat
  | .nil => 1
  | .join a b => mass a + mass b + 1
  | .batch t xs _ _ => mass t + xs.length + 1

theorem n_le_mass (s : Tree) : (ids s).length ≤ mass s := by
  induction s <;> simp [mass, ids] <;> omega

theorem mass_pos (s : Tree) : 0 < mass s := by
  cases s <;> simp [mass]

end LinearMatroid.Two
