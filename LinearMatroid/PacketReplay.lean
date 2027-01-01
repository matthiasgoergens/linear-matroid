import LinearMatroid.PacketSplice

/-! Reusing imperfect marks on a full ground set. -/
namespace LinearMatroid.PacketReplay

/-- The two proxy orders can disagree. Each must satisfy the bound
on old marks, and the intersection of contradictory new marks is
charged against the true order. -/
theorem phase {n r u v yes no old fw bw good bad both f b : Nat}
    (parts : n = u + yes + no)
    (forward : r ≤ fw + yes + old)
    (backward : n ≤ r + bw + no + old)
    (front : fw ≤ good + f) (back : bw ≤ bad + f)
    (overlap : both ≤ b) (live : u + both = v + good + bad)
    : v ≤ 2*f + 2*old + b := by omega

/-- Pointwise certificates survive adaptive refinement of the
transcript. This applies even to orders selected after the fact. -/
theorem replay {α : Type} (allowed : Nat → α → Prop)
    (cost : Nat → α → Nat) (b : Nat)
    (zero : ∀ x, cost 0 x = 0)
    (nested : ∀ i x, allowed (i+1) x → allowed i x)
    (step : ∀ i x, allowed (i+1) x → cost (i+1) x ≤ cost i x + b)
    (i : Nat) (x : α) (ok : allowed i x) : cost i x ≤ i*b := by
  induction i with
  | zero => simp [zero]
  | succ i ih =>
    have a := step i x ok
    have c := ih (nested i x ok)
    rw [Nat.succ_mul]
    omega

/-- A uniform error floor suffices for all rounds up to the horizon. -/
theorem decay (u : Nat → Nat) (floor : Nat)
    (step : ∀ i, 2*u (i+1) ≤ u i + floor)
    (i : Nat) : 2^i * u i ≤ u 0 + 2^i * floor := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := Nat.mul_le_mul_left (2^i) (step i)
    rw [Nat.mul_add, ← Nat.mul_assoc] at h
    rw [Nat.pow_succ, Nat.mul_assoc _ 2 floor, Nat.mul_comm 2 floor,
      ← Nat.mul_assoc _ floor]
    omega

end LinearMatroid.PacketReplay
