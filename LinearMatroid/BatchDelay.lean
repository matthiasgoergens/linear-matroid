import LinearMatroid.BatchInsertion

/-! A trigger survives through every sampled round up to its first
exclusion. The first round with no new exclusion can therefore be late. -/
namespace LinearMatroid.BatchDelay
variable {α : Type}

/-- Triggers still active just before trial i under forced retries. -/
def active (sample : Nat → α → Prop) : Nat → α → Prop
  | 0, _ => True
  | i+1, x => active sample i x ∧ sample i x

theorem firstExclusion (sample : Nat → α → Prop) (i : Nat) (x : α) :
    (active sample i x ∧ ¬ sample i x) ↔
    (∀ j < i, sample j x) ∧ ¬ sample i x := by
  have h : active sample i x ↔ ∀ j < i, sample j x := by
    induction i with
    | zero => simp [active]
    | succ i ih =>
      rw [active, ih]
      constructor
      · rintro ⟨h,a⟩ j hj
        by_cases e : j = i
        · exact e.symm ▸ a
        exact h j (by omega)
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  rw [h]

/-- At q=1/32, putting k=32^m/4 centres the number of fresh
trigger exclusions near one quarter. -/
theorem centre (m : Nat) :
    (32 : Rat)^m / 4 * (1/32 : Rat)^m * (31/32) = 31/128 := by
  induction m with
  | zero => simp; grind
  | succ m ih => rw [Rat.pow_succ, Rat.pow_succ]; grind

/-- A union bound before the central trial. -/
theorem delay (early bad centreHit delayed : Rat)
    (a : early ≤ 1/64) (b : bad ≤ 1/64) (c : centreHit ≤ 31/128)
    (unionBound : 1 ≤ early + bad + centreHit + delayed) :
    1/2 ≤ delayed := by grind

/-- Comparing a single weighted term to the whole unweighted bill. -/
theorem separation (total centreMass scale weight : Rat)
    (w : 0 ≤ weight) (upper : total ≤ 4*scale)
    (lower : scale/4 ≤ centreMass) :
    weight*total/16 ≤ weight*centreMass := by
  have := Rat.mul_nonneg w (show 0 ≤ 16*centreMass - total by grind)
  grind

end LinearMatroid.BatchDelay

/-- For targets independent of the first empty trigger round,
the fresh-label weighting cancels exactly. -/
theorem LinearMatroid.BatchDelay.cancel (i : Nat) (mass : Rat) :
    (32/31 : Rat)^i * ((31/32 : Rat)^(i+1) * mass) = 31/32 * mass := by
  have := LinearMatroid.BatchInsertion.odds mass i
  grind
