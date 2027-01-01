import LinearMatroid.MaskBoundary

/-! Compression by local comparisons and a shared sample of predecessors. -/
namespace LinearMatroid.RunBatch

theorem protects (b y z : Nat) (lo tie : Nat → Nat)
    (valid : lo b ≤ b)
    (known : (lo b ≤ lo y ∧ (lo b = lo y → tie b < tie y)) ∨
             (b < z ∧ z ≤ lo y)) :
    lo b < lo y ∨ (lo b = lo y ∧ tie b < tie y) := by omega

/-- At a branch, every preferred child skipped on the way to the owner
contains a distinct membership deletion. -/
theorem skips {α : Type} (prior edits : List α) (nd : prior.Nodup)
    (paid : prior ⊆ edits) (D : Nat) (cap : edits.length ≤ D) :
    prior.length + 1 ≤ D + 1 := by
  have := nd.length_le_of_subset paid
  omega

/-- Fourth-root potential ratio r for one repair child, z its volume ratio.
The polynomial inequality avoids taking roots in the formalization. -/
theorem tangent (r z : Rat) (h : r*r*r*r ≤ z) : 64*r ≤ 3+65536*z := by
  have := MaskBoundary.sq (16*r-1)
  have := MaskBoundary.sq (256*r*r-1)
  grind

theorem shrink (a b c d proxy z : Rat)
    (volume : 16384*z ≤ 1)
    (repair : 64*(a+b+c+d) ≤ 12+65536*z)
    (compressed : 4*proxy ≤ 1) : 2*(a+b+c+d+proxy) ≤ 1 := by grind

theorem rates (miss child : Rat)
    (small : 2*65536*65536*miss ≤ 1)
    (bound : 65536*child ≤ 2 + 65536*(2*65536-2)*(2*miss)) :
    16384*child ≤ 1 := by grind

end LinearMatroid.RunBatch
