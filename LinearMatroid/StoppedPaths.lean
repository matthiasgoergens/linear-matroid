import Std

namespace LinearMatroid.StoppedPaths

/-- Membership in a tested interval and exclusion of both child
subtrees certify the path through the terminal node. A bit string
represents left/right decisions. -/
theorem through_stop (w terminal slot : List Bool)
    (inTest : w <+: slot) (valid : terminal <+: slot)
    (neither : ∀ b : Bool, ¬ (w ++ [b] <+: terminal)) :
    terminal <+: w := by
  rcases List.prefix_or_prefix_of_prefix inTest valid with h | h
  · obtain ⟨tail,rfl⟩ := h
    cases tail with
    | nil => simp
    | cons b bs =>
      exact False.elim (neither b ⟨bs, by simp⟩)
  · exact h

/-- l,r are posterior child masses, s is interval success and j the
joint mass of success and termination outside both children. -/
theorem test (l r s j : Rat)
    (hl : 4*l ≤ 3) (hr : 4*r ≤ 3) (hs : 3 ≤ 4*s) :
    (1 ≤ 16*l ∧ 1 ≤ 16*r) ∨ 1 ≤ 32*j ∨
      (3 ≤ 16*(1-l-r) ∧ 6*j ≤ 1-l-r ∧ 3 ≤ 4*s) := by
  grind

/-- Expected test count. Each entry stores unconditional visit mass,
information contribution in bits, and mass of completed paths. -/
structure Test where
  visit : Rat
  info : Rat
  done : Rat

def Paid (t : Test) : Prop :=
  0 ≤ t.info ∧ 0 ≤ t.done ∧
  (t.visit ≤ 16*t.info ∨ t.visit ≤ 32*t.done)

theorem budget (ts : List Test) (n H : Rat) (ok : ∀ t ∈ ts, Paid t)
    (chain : (ts.map Test.info).sum ≤ H)
    (once : (ts.map Test.done).sum ≤ n) :
    2*(ts.map Test.visit).sum ≤ 32*H+64*n := by
  induction ts generalizing n H with
  | nil => simp at *; grind
  | cons t ts ih =>
    have h := ok t (by simp)
    unfold Paid at h
    simp only [List.map_cons, List.sum_cons] at chain once ⊢
    have := ih (n-t.done) (H-t.info) (fun x hx => ok x (by simp [hx]))
      (by grind) (by grind)
    grind

end LinearMatroid.StoppedPaths
