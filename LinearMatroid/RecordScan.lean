import LinearMatroid.ClassScale

/-! A single pointer per projected parallel class. A positive answer
replaces the pointer and is possible only at a new price record. -/
namespace LinearMatroid.RecordScan
open Classical
variable {α : Type} (ball : α → α → Prop)

noncomputable def update (z y : α) := if ball y z then z else y

def Valid (xs : List α) (z : α) := ∀ x ∈ xs, ball x z

theorem record {xs : List α} {z y : α} (old : Valid ball xs z)
    (lt : α → α → Prop) (nest : ∀ x ∈ xs, ¬ lt y x → ∀ u, ball x u → ball y u)
    (hit : ¬ ball y z) : ∀ x ∈ xs, lt y x := by
  intro x hx
  exact Classical.byContradiction fun h => hit (nest x hx h z (old x hx))

theorem step {xs : List α} {z y : α} (old : Valid ball xs z)
    (self : ball y y)
    (chain : ∀ x ∈ xs, (∀ u, ball x u → ball y u) ∨ (∀ u, ball y u → ball x u)) :
    Valid ball (y::xs) (update ball z y) := by
  unfold update
  split
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · assumption
    exact old x mem
  · rename_i miss
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact self
    rcases chain x mem with sub|sub
    · exact (miss (sub z (old x mem))).elim
    exact sub y self

theorem scan (xs : List α) (z : α) (self : ∀ y ∈ xs, ball y y)
    (chain : ∀ y ∈ xs, ∀ x ∈ xs,
      (∀ u, ball x u → ball y u) ∨ (∀ u, ball y u → ball x u)) :
    Valid ball xs (xs.foldr (fun y u => update ball u y) z) := by
  induction xs with
  | nil => simp [Valid]
  | cons y ys ih =>
    simp only [List.mem_cons] at self chain
    exact step ball (ih (fun x h => self x (.inr h))
      (fun a ha x hx => chain a (.inr ha) x (.inr hx))) (self y (.inl rfl))
      (fun x hx => chain y (.inl rfl) x (.inr hx))

/-- Success mass v loses a fraction w/2 of its weight. Each skip
branches into two children of twice its original weight. -/
theorem visit (w v u next : Rat)
    (h : next ≤ (1-v-u) + (1-w/2)*v + 4*u) :
    next + w*v/2 ≤ 1 + 3*u := by grind

theorem price (w v tau p probes : Rat)
    (charge : tau * probes ≤ v) (pos : 0 ≤ w) (eq : w*tau = p) :
    p*probes ≤ w*v := by
  have := Rat.mul_nonneg pos (show 0 ≤ v-tau*probes by grind)
  rw [← eq]; grind

/-- Sum of the integer numerators of the block discounts. -/
theorem geometric (k : Nat) :
    ((List.range (k+1)).map (fun j => 2^j)).sum + 1 = 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.pow_succ]
    omega

/-- A block starting at 4^j contains at most 3*4^j positions.
Its reciprocal discount is 2^(k-j). -/
theorem block (j k : Nat) (h : j ≤ k) :
    3*4^j * 2^(k-j) = 3*2^k * 2^j := by
  have a : 4^j = 2^j * 2^j := by rw [← Nat.mul_pow]
  have b : 2^j * 2^(k-j) = 2^k := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [a]
  calc
    _ = 3*(2^j * 2^(k-j))*2^j := by ac_rfl
    _ = _ := by rw [b]

end LinearMatroid.RecordScan
