import LinearMatroid.Cover

/-! Rank, tightness and sign arithmetic for the cyclic-flat release test. -/
namespace LinearMatroid.CyclicPilot
variable {α : Type}

def withoutLabel (U : Mask α) (x : α) : Mask α := fun i => U i ∧ i ≠ x

def core (M : Rank α) (U : Mask α) : Mask α :=
  fun x => U x ∧ M.r U = M.r (withoutLabel U x)

theorem restore {U : Mask α} {x : α} (mem : U x) :
    add x (withoutLabel U x) = U := by
  funext i
  simp only [add, withoutLabel]
  grind

theorem coreMono (M : Rank α) {U V : Mask α} (sub : Sub U V) :
    Sub (core M U) (core M V) := by
  rintro x ⟨hx,eq⟩
  have h := M.diminish x (withoutLabel U x) (withoutLabel V x) (fun i hi => ⟨sub i hi.1,hi.2⟩)
  have t := (M.step x (withoutLabel V x)).1
  rw [restore hx, restore (sub x hx)] at h
  rw [restore (sub x hx)] at t
  exact ⟨sub x hx, by omega⟩

/-- A partially filled bundle survives passage to the cyclic core
of any tight set containing it. -/
theorem partialInside (M : Rank α) (q : Nat) (w : Mask α → Nat)
    (feasible : ∀ T, w T ≤ q * M.r T) {U : Mask α} {x : α}
    (tight : w U = q * M.r U) (mem : U x)
    (partialMass : w U < w (withoutLabel U x) + q) : core M U x := by
  have low := (M.step x (withoutLabel U x)).1
  rw [restore mem] at low
  refine ⟨mem, ?_⟩
  apply Classical.byContradiction
  intro h
  have e := Nat.mul_le_mul_left q (show M.r (withoutLabel U x) + 1 ≤ M.r U by omega)
  rw [Nat.mul_add, Nat.mul_one] at e
  have := feasible (withoutLabel U x)
  omega

/-- Closing the tight set cannot add an exterior bundle with positive mass. -/
theorem positiveOutside (M : Rank α) (q : Nat) (w : Mask α → Nat)
    (feasible : ∀ T, w T ≤ q * M.r T) {U : Mask α} {x : α}
    (tight : w U = q * M.r U) (positive : w U < w (add x U)) :
    M.r U < M.r (add x U) := by
  apply Classical.byContradiction
  intro h
  have := Nat.mul_le_mul_left q (Nat.le_of_not_lt h)
  have := feasible (add x U)
  omega

/-- A coin oriented to increase the score pays for its bias through
a common integer height. The coefficient may be less than q. -/
theorem bias (a q u v l h : Nat) (cap : a ≤ q) (mono : u ≤ v)
    (bit : v ≤ 1) (detect : u < v → l < h) :
    a*(v-u) ≤ q*(h-l) := by
  by_cases e : u = v
  · simp [e]
  have d := detect (by omega)
  exact Nat.mul_le_mul cap (by omega)

/-- On a prefix, greedy's shortfall against sampled winners and a
rank cap together bound the mass missing from full bundles outside it.
Variables are measured in copies. -/
theorem prefixLoss (asked inside outside full target excess cap loss : Nat)
    (total : asked = inside + outside) (lower : target ≤ asked + excess)
    (upper : inside ≤ cap) (miss : loss + outside ≤ full) :
    loss + target ≤ full + cap + excess := by omega

end LinearMatroid.CyclicPilot
