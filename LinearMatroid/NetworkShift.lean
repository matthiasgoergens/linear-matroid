import LinearMatroid.RunNetwork

/-! Disjoint paths for separated demands and a degree budget for
the number of destinations reachable at bounded charge. -/
namespace LinearMatroid.NetworkShift
open RunNetwork

theorem separate {V E : Type} (src dst : E → V) (pos : E → Nat)
    (wire : V → V → Prop)
    (sound : ∀ b z, Walk wire (src b) (dst z) → pos b < pos z)
    {late early : E} (order : pos early ≤ pos late) {u v : V}
    (left : Walk wire (src late) u) (right : Walk wire v (dst early)) :
    u ≠ v := by
  rintro rfl
  exact Nat.not_lt_of_ge order (sound _ _ (splice left right))

private theorem degree (d : Nat) : d+1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

/-- Unfold a network from one input. Stopping consumes one possible
destination. At a vertex of outdegree d, even stopping pays d.
An over-budget subtree may always be pruned. -/
inductive Count : Nat → Nat → Prop where
  | prune (b : Nat) : Count b 0
  | branch {b d n : Nat} (children : List Nat)
      (fan : children.length = d)
      (sub : ∀ c ∈ children, Count b c)
      (size : n ≤ 1 + children.sum) : Count (b+d) n

private theorem sumCap (cs : List Nat) (k : Nat) (h : ∀ c ∈ cs, c ≤ k) :
    cs.sum ≤ cs.length * k := by
  induction cs with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    specialize ih (fun c hc => h c (by simp [hc]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem destinations {b n : Nat} (h : Count b n) : n ≤ 2^b := by
  induction h with
  | prune => exact Nat.zero_le _
  | @branch b d n cs fan _ size ih =>
    have cap := sumCap cs (2^b) ih
    rw [fan] at cap
    have hd := Nat.mul_le_mul_right (2^b) (degree d)
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    rw [Nat.add_mul, Nat.one_mul] at hd
    rw [Nat.add_comm b d, Nat.pow_add]
    omega

/-- Each of r shifts needs m paths. At most m * 2^b demands
can use paths costing at most b, across all shifts together. -/
theorem wireCost (r m b short long wires : Nat)
    (total : short + long = r*m)
    (few : short ≤ m * 2^b)
    (expensive : long * (b+1) ≤ r*wires)
    (many : 2 * 2^b ≤ r) (pos : 0 < r) :
    m * (b+1) ≤ 2*wires := by
  have q := Nat.mul_le_mul_right m many
  rw [Nat.mul_assoc, Nat.mul_comm (2^b) m] at q
  have h : r*m ≤ 2*long := by omega
  have h' := Nat.mul_le_mul_right (b+1) h
  rw [Nat.mul_assoc, Nat.mul_assoc] at h'
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm r 2]
  omega

end LinearMatroid.NetworkShift
