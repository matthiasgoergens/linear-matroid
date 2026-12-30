import LinearMatroid.BatchInsertion

/-! The contraction batch is the only message from an earlier trial.
After charging its entropy, extend the freshness window one step. -/
namespace LinearMatroid.BatchMemory
open LocalTimes PairCert PrefixRebuild
variable {α : Type} {M : Rank α} {lt : α → α → Prop}
variable {C T H V G L : Mask α}

/-- Decode a failure bit only if the earlier passing labels do not
already span the key. The decoder knows the prices. -/
theorem query (E : Ground α) {y : α}
    (trans : ∀ a b c, lt a b → lt b c → lt a c) (irr : ¬ lt y y)
    (good : covers M lt C T H (fun x => V x ∧ ¬ L x))
    (fail : ¬ spans M (floorSet lt C T H y) y) :
    ¬ spans M (floorSet lt C T (fun x => V x ∧ ¬ L x ∧ lt x y) y) y := by
  have h := (hit E trans irr good fail).2
  intro pos
  apply h
  intro inc
  apply pos
  apply Rank.smaller _ inc
  simp only [Sub, floorSet, add]
  grind

/-- At lag k+1 the survival factor and the freshness multiplier
fit inside two copies of delta's geometric decay. -/
theorem decay (w : Rat) (hw : 0 ≤ w) (bound : w ≤ 32/31) (k : Nat) :
    (w/2)^(k+1) ≤ (3/4 : Rat)^k * (3/4 : Rat)^k := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    rw [Rat.pow_succ (w/2) (k+1), Rat.pow_succ (3/4 : Rat) k]
    have := Rat.mul_nonneg (show 0 ≤ w/2 by grind)
      (show 0 ≤ (3/4 : Rat)^k * (3/4 : Rat)^k - (w/2)^(k+1) by grind)
    have sq : 0 ≤ (3/4 : Rat)^k * (3/4 : Rat)^k := by
      generalize (3/4 : Rat)^k = x
      by_cases hx : 0 ≤ x
      · exact Rat.mul_nonneg hx hx
      have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
      grind
    have := Rat.mul_nonneg sq (show 0 ≤ 9/16 - w/2 by grind)
    grind

/-- Propagate a linear envelope for the weighted count. -/
theorem extend (d x y budget entropy : Rat)
    (nd : 0 ≤ d) (nb : 0 ≤ budget) (ne : 0 ≤ entropy)
    (prior : x ≤ budget - 4*d*(budget+entropy))
    (step : y ≤ (1+d)*x + d*entropy) :
    y ≤ budget - 4*(3/4*d)*(budget+entropy) := by
  have := Rat.mul_nonneg nd
    (show 0 ≤ budget - 4*d*(budget+entropy) - x by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg nd nd) (Rat.add_nonneg nb ne)
  grind

theorem window (x : Nat → Rat) (h : Nat) (budget entropy : Rat)
    (nb : 0 ≤ budget) (ne : 0 ≤ entropy)
    (start : x h ≤ budget - 4*(3/4 : Rat)^h*(budget+entropy))
    (step : ∀ k, h ≤ k → x (k+1) ≤ (1+(3/4 : Rat)^k)*x k + (3/4 : Rat)^k*entropy)
    (k : Nat) (hk : h ≤ k) :
    x k ≤ budget - 4*(3/4 : Rat)^k*(budget+entropy) := by
  induction hk with
  | refl => exact start
  | @step i hi ih =>
    rw [Rat.pow_succ, Rat.mul_comm ((3/4 : Rat)^i)]
    have pos : 0 ≤ (3/4 : Rat)^i := by
      clear hi ih
      induction i with
      | zero => simp; grind
      | succ j hj => rw [Rat.pow_succ]; exact Rat.mul_nonneg hj (by grind)
    exact extend _ _ _ _ _ pos nb ne ih (step i hi)

end LinearMatroid.BatchMemory
