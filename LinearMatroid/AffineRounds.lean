import LinearMatroid.AffineRows

/-! Deterministic parts of the batch recovery and exposure bounds.
See AFFINE_ROUNDS.md. -/
namespace LinearMatroid.AffineRounds

/-- If the prefix separates the old subspace, each new coset contains
at most one vector in the enlarged prefix kernel. -/
theorem kernel_injective {α β γ : Type} (old : α → Prop) (prefixKey : α → β)
    (coset : α → γ) (diff : α → α → α) (zero : α) (blank : β)
    (same : ∀ x y, coset x = coset y → old (diff x y))
    (linear : ∀ x y, prefixKey x = prefixKey y → prefixKey (diff x y) = blank)
    (clear : ∀ v, old v → prefixKey v = blank → v = zero)
    (cancel : ∀ x y, diff x y = zero → x = y)
    (x y : α) (hx : prefixKey x = blank) (hy : prefixKey y = blank)
    (eq : coset x = coset y) : x = y :=
  cancel x y (clear _ (same x y eq) (linear x y (hx.trans hy.symm)))

/-- The temporary space has room for the next batch even if the
unfinished rows and the new rows all impose independent constraints. -/
theorem room (old pending fresh nextDim m loss : Nat)
    (plan : old + pending + fresh + nextDim ≤ m)
    (cost : loss ≤ pending + fresh) :
    pending + fresh + nextDim ≤ m - old ∧
    nextDim ≤ pending + fresh + nextDim - loss := by omega

/-- In the last row the tied slice rules out all but one dimension
of perturbations within the m-dimensional space of affine prefix forms. -/
theorem last (m r d u : Nat) (large : 3 ≤ m) (budget : 16 * (r*d) ≤ m)
    (seen : u ≤ 2 * (r*d)) : 1 < m - u := by omega

/-- All denominators are cleared. For 2^(2d-t) ≤ 1/128 and
Q ≤ r(d+1)2^t/128 the sum of the two geometric tails is ≤ r/32. -/
theorem tails (r d scale count Q total : Nat)
    (small : 128*count ≤ scale) (cost : 128*Q ≤ r*(d+1)*scale)
    (bound : total ≤ 2*(r*(d+1)*count + Q)) :
    32*total ≤ r*(d+1)*scale := by
  have h := Nat.mul_le_mul_left (r*(d+1)) small
  rw [← Nat.mul_assoc, Nat.mul_comm _ 128, Nat.mul_assoc] at h
  omega

/-- The prefix is still proper if extensions used less than r bits. -/
theorem proper (m r t extra : Nat) (base : r*(t+1) ≤ m)
    (ok : extra < r) : r*t + extra < m := by
  rw [Nat.mul_add,Nat.mul_one] at base
  omega
end LinearMatroid.AffineRounds
