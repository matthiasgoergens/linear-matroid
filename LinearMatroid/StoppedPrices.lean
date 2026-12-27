import LinearMatroid.GaussianCut

/-! Finite accounting for stopped mask prices. Gaussian laws and the
smoothing comparison are external. Values below are in rational units. -/
namespace LinearMatroid.StoppedPrices
open GaussianCut

theorem liveDistance {k h dead pair lost : Nat}
    (sep : h ≤ pair) (few : 2*dead ≤ h) (sub : lost ≤ dead) (_ : pair ≤ k) :
    h ≤ 2*(pair-lost) := by omega

/-- Backward comparison when the conditional gain dominates the
remaining reference price. E is an abstract conditional expectation. -/
theorem hybrid {α : Type} (E : α → (α → Rat) → Rat)
    (mono : ∀ x f g, (∀ y, f y ≤ g y) → E x f ≤ E x g)
    (V : Nat → α → Rat) (step : ∀ t x, V (t+1) x ≤ E x (V t))
    (pay : Nat → α → Rat) (endpay : ∀ x, V 0 x ≤ pay 0 x)
    (roll : ∀ t x, E x (pay t) ≤ pay (t+1) x) (t : Nat) (x : α) :
    V t x ≤ pay t x := by
  induction t generalizing x with
  | zero => exact endpay x
  | succ t ih => exact Rat.le_trans (step t x) (Rat.le_trans (mono x _ _ ih) (roll t x))

/-- A price below zero costs at most its overshoot times the rank
bound. The same bound works for the maximising basis. -/
theorem overshoot {α : Type} (xs : List α) (z slack loss : α → Rat)
    (N : Rat) (hz : ∀ i, 0 ≤ z i + loss i) (hn : ∀ i, 0 ≤ loss i)
    (hs : ∀ i, 0 ≤ slack i) (cap : ∀ i, slack i ≤ N) :
    0 ≤ sm xs (fun i => z i * slack i + loss i * N) := by
  apply sm_pos
  intro i
  have := Rat.mul_nonneg (hz i) (hs i)
  have := Rat.mul_nonneg (hn i) (show 0 ≤ N - slack i by have := cap i; grind)
  grind

/-- Work in units of the expected positive part of the reference
increment. At most one quarter is lost in the fallback. -/
theorem absorb (K W S low high ref total fee : Rat)
    (gain : 0 ≤ K) (width : 0 < W)
    (cost : low + high ≤ 2*S + 2*W*K)
    (start : 8*W*K - (low + high) ≤ ref)
    (comparison : ref ≤ total) (upper : total ≤ fee)
    (rare : fee ≤ 2*W*K) : 2*W*K ≤ S := by
  have := Rat.mul_nonneg (Rat.le_of_lt width) gain
  grind

end LinearMatroid.StoppedPrices
