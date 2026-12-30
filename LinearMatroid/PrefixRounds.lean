import LinearMatroid.LatticeRounds

/-! Hidden batches of winners. A filled prefix inside the independent
part of a leaf forces all its winners so far and caps the total local
occupancy. A test of a trimmed candidate has conditional hit rate ≤ 2/3. -/
namespace LinearMatroid.PrefixRounds

theorem forced (before rankBefore taken t later b : Nat)
    (ind : before ≤ rankBefore) (cap : taken ≤ t)
    (tight : before + taken = rankBefore + t)
    (whole : before + taken + later ≤ rankBefore + b) :
    taken = t ∧ taken + later ≤ b := by omega

/-- Restricting the candidate to b labels charges the discarded
labels to its extras over the witness. -/
theorem trim (both extra absent b miss : Nat)
    (cap : both + absent ≤ b)
    (lost : miss ≤ absent + (both + extra - b)) :
    miss ≤ absent + extra := by omega

theorem quarter (t b : Nat) (le : t ≤ 4*b) : t ≤ 4 * min t b := by omega

/-- M is the number of candidate labels still available, after
i distinct pairs have been removed from a leaf of size 2b. -/
theorem odds (M b i : Nat) (cap : M ≤ b) (early : 4*i ≤ b) :
    3*M ≤ 2*(2*(b-i)) := by omega

/-- A finite binary tree of conditional hit probabilities. The score
is multiplied by 1/4 per miss. -/
def moment {σ : Type} (p : σ → Rat) (step : σ → Bool → σ) : Nat → σ → Rat
  | 0, _ => 1
  | k+1, s => p s * moment p step k (step s true) +
    ((1 - p s)/4) * moment p step k (step s false)

theorem decay {σ : Type} (p : σ → Rat) (step : σ → Bool → σ)
    (lo : ∀ s, 0 ≤ p s) (hi : ∀ s, 3*p s ≤ 2) (k : Nat) (s : σ) :
    moment p step k s ≤ (3/4 : Rat)^k := by
  induction k generalizing s with
  | zero => simp [moment]
  | succ k ih =>
    have h := hi s
    have a := Rat.mul_le_mul_of_nonneg_left (ih (step s true)) (lo s)
    have b := Rat.mul_le_mul_of_nonneg_left (ih (step s false))
      (show 0 ≤ (1 - p s)/4 by grind)
    have c := Rat.mul_le_mul_of_nonneg_right h
      (Rat.pow_nonneg (n := k) (by grind : (0:Rat) ≤ 3/4))
    rw [moment,Rat.pow_succ]
    grind

/-- The score comparison at a parent reads one threshold of its slope. -/
theorem decode (b p t j : Int) (pos : 0 < b) :
    LatticeRounds.score t 0 (6*b*p) <
      LatticeRounds.score t b (6*b*p-(2*j+1)*b) ↔ j < t := by
  unfold LatticeRounds.score
  by_cases h : j < t
  · have := Int.mul_pos (show 0 < 2*t - (2*j+1) by omega) pos
    grind
  · have := Int.mul_pos (show 0 < 2*j+1 - 2*t by omega) pos
    grind

end LinearMatroid.PrefixRounds
