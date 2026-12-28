import LinearMatroid.BatchBridge

/-! Finite estimates for PRICE_WINDOW.md. -/
namespace LinearMatroid.PriceWindow

/-- A path of signs with bounded steps leaves no larger gap in the
ordered list of all scores. Here the path starts below the gap. -/
theorem noGap (xs : Nat → Rat) (n : Nat) (a b : Rat)
    (start : xs 0 ≤ a) (finish : b ≤ xs n)
    (avoid : ∀ i ≤ n, xs i ≤ a ∨ b ≤ xs i)
    (step : ∀ i < n, xs (i+1) ≤ xs i + 2) : b ≤ a + 2 := by
  induction n with
  | zero => grind
  | succ n ih =>
    rcases avoid n (by omega) with h|h
    · have := step n (by omega)
      grind
    exact ih h (fun i hi => avoid i (by omega)) (fun i hi => step i (by omega))

/-- The two shifted lists return to equal counts after i pairs
exactly when the next gap exceeds twice the shift. -/
theorem gap (r t u : Rat) :
    t + u < r - u ↔ 2*u < r-t := by grind

/-- Sum of gap contributions to the expected crossing count with the shift
uniform in [0,1]. One excursion is compulsory and every gap adds
its width to the conditional mean. -/
def gaps (a : Rat) : List Rat → Rat
  | [] => 0
  | b::bs => (a-b) + gaps b bs

theorem telescope (a b : Rat) (xs : List Rat) :
    gaps a (xs ++ [b]) = a-b := by
  induction xs generalizing a with
  | nil => simp [gaps] <;> grind
  | cons x l ih => simp only [List.cons_append,gaps,ih]; grind

/-- Positive curvature of minus log of the taper, multiplied by
the taper (1-x²)², has no singularity. -/
theorem curvature (x : Rat) (l : 0 ≤ x) (u : x ≤ 1) :
    4*(1+x*x) ≤ 8 := by
  have := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1+x by grind)
  grind

/-- The discarded row is absent when estimating the tail. Restoring
it keeps at least half of the normalising constant. -/
theorem restore (tailMass total restored bill : Rat)
    (half : 2*tailMass ≤ total) (kept : total-tailMass ≤ restored)
    (numerator : bill ≤ 8*tailMass) (rate : Rat) (nn : 0 ≤ rate)
    (rare : tailMass ≤ rate*total) : bill ≤ 16*rate*restored := by
  have := Rat.mul_nonneg nn (show 0 ≤ 2*restored-total by grind)
  grind

/-- A common price direction is charged only for incident rows. -/
theorem precision (s p rate fisher : Rat) (hs : 0 < s)
    (rare : 2*p*rate ≤ s) (charge : s*fisher ≤ s + 16*p*rate) :
    fisher ≤ 9 := by
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos hs (show 0 < fisher-9 by grind)
  grind

end LinearMatroid.PriceWindow
