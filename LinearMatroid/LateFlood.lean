import LinearMatroid.EraseFlood
import LinearMatroid.PosteriorFlood

namespace LinearMatroid.LateFlood

/-- At an earlier resolved row the released comparison has an answer
implied by the public interval, for both kinds of encounter. -/
theorem implied (lo hi t slot : Nat) (l : lo ≤ slot) (h : slot ≤ hi)
    (known : ¬ AmbiguousFlood.Amb lo hi t) :
    slot < t ↔ hi < t := by
  unfold AmbiguousFlood.Amb at *
  omega

/-- A likelihood calculation for a guessed message. The true mass at
(message, auxiliary leaf, transcript) is at most the joint mass of
that leaf and transcript with just the message held fixed as a program.
Drawing the leaf and then only the unforced replies gives the code. -/
theorem eraseMass (actual leaf kept forced prior code : Rat)
    (nonneg : 0 ≤ prior) (sub : actual ≤ leaf * (kept * forced))
    (gen : code = prior * leaf * kept) :
    prior * actual ≤ code * forced := by
  have := Rat.mul_le_mul_of_nonneg_left sub nonneg
  grind

/-- To charge only the selected posterior likelihood ratios, use the
posterior kernels on the complement and public kernels on the selection. -/
theorem spliceMass (posterior publicRest publicPart hiddenRest hiddenPart
    prior joint code : Rat)
    (jointLaw : joint = posterior * publicRest * publicPart)
    (mixed : code = prior * hiddenRest * publicPart) :
    prior * (hiddenRest * hiddenPart) * joint =
      code * (posterior * publicRest * hiddenPart) := by
  grind

/-- Many passes must be slow if the final survivor count is large.
Count only a chosen set of fast passes, with multiplicities zero or one. -/
theorem manyPasses (r f : Nat → Nat) (q k : Nat)
    (step : ∀ i, i < k → q^(f (i+1) - f i) * r (i+1) ≤ r i)
    (inc : ∀ i, i < k → f i ≤ f (i+1)) (start : f 0 = 0) :
    q^(f k) * r k ≤ r 0 := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    specialize ih (fun i le => step i (by omega)) (fun i le => inc i (by omega))
    have a := Nat.mul_le_mul_left (q^(f k)) (step k (by omega))
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (inc k (by omega))] at a
    exact Nat.le_trans a ih

/-- Common scaled bound for the two exceptional counts and helper
cardinality. All counts may be multiplied by a common denominator. -/
theorem transfer (E F S D : Nat)
    (early : 2^31 * E ≤ 2^22 * S)
    (late : 2^30 * F ≤ 2^22 * S)
    (helpers : 2^32 * S ≤ 2^22 * S + D) :
    100*(E+F) ≤ S ∧ 2^31 * S ≤ D := by omega

end LinearMatroid.LateFlood
