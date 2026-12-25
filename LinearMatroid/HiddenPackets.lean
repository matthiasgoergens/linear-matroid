import LinearMatroid.HiddenHierarchy
import LinearMatroid.PacketGreedy

namespace LinearMatroid.HiddenPackets
variable {α : Type}

/-- Every packet touched by a mixed connected component has an
incident cross-packet exchange, regardless of packet fragmentation. -/
theorem contact (S P : Mask α) (edge : α → α → Prop)
    (conn : ∀ A : Mask α, (∃ x, S x ∧ A x) → (∃ y, S y ∧ ¬ A y) →
      ∃ x y, S x ∧ S y ∧ A x ∧ ¬ A y ∧ edge x y)
    (touch : ∃ x, S x ∧ P x) (mixed : ¬ Sub S P) :
    ∃ x y, S x ∧ S y ∧ P x ∧ ¬ P y ∧ edge x y := by
  apply conn P touch
  exact Classical.byContradiction fun h => mixed fun x sx =>
    Classical.byContradiction fun hx => h ⟨x,sx,hx⟩

/-- A collision in a shifted cell of width w requires fewer than w
sampled positions between the endpoints, counting multiplicity. -/
theorem collision (a d u w : Nat) (pos : 0 < w)
    (same : (a+u)/w = (a+d+u)/w) : d < w := by
  by_cases h : d < w
  · exact h
  have t := Nat.div_le_div_right (c := w)
    (show a+u+w ≤ a+d+u by omega)
  rw [Nat.add_div_right _ pos] at t
  omega

/-- At most d of w possible shift residues split two positions d
apart. The splitting residues fit at the top of the period. -/
theorem separation (a d w : Nat) (pos : 0 < w)
    (diff : a/w ≠ (a+d)/w) : w ≤ a%w + d := by
  apply Classical.byContradiction
  intro h
  have t : a+d = a%w+d+w*(a/w) := by
    have := Nat.mod_add_div a w
    omega
  rw [t,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (show a%w+d < w by omega),Nat.zero_add] at diff
  exact diff rfl

/-- Given a count X with mean z and variance ≤ z, the lower tail
X < w has probability at most 4w/z by the second moment estimate. -/
theorem tail (p z w : Rat) (_hp : 0 ≤ p) (cap : p ≤ 1)
    (hz : 0 < z) (hw : 1 ≤ w)
    (moment : 2*w ≤ z → p*z*z ≤ 4*z) : p*z ≤ 4*w := by
  by_cases large : 2*w ≤ z
  · have := moment large
    apply Classical.byContradiction
    intro h
    have := Rat.mul_pos hz (show 0 < p*z-4 by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ z by grind) (show 0 ≤ 1-p by grind)
    grind

/-- A terminal packet touches at most b components. Each gives
at most c possible neighbours. -/
theorem degree (ds : List Nat) (b c : Nat) (size : ds.length ≤ b)
    (each : ∀ d ∈ ds, d ≤ c) : ds.sum ≤ b*c := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right c size)
  clear size
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have := each x (by simp)
    have := ih (fun y hy => each y (by simp [hy]))
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end LinearMatroid.HiddenPackets
