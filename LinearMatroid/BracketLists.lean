import LinearMatroid.ForecastChain
import LinearMatroid.Expiry

/-! Two rank forecasts suffice for all lists in a common interval group. -/
namespace LinearMatroid.BracketLists

def below (t : Nat) : List Nat → Nat
  | [] => 0
  | z :: zs => if z ≤ t then max z (below t zs) else below t zs

def above (t top : Nat) : List Nat → Nat
  | [] => top
  | z :: zs => if t ≤ z then min z (above t top zs) else above t top zs

theorem left (t : Nat) (zs : List Nat) :
    (below t zs = 0 ∨ below t zs ∈ zs) ∧ below t zs ≤ t ∧
    ∀ z ∈ zs, z ≤ t → z ≤ below t zs := by
  induction zs with
  | nil => simp [below]
  | cons z zs ih =>
    simp only [below, List.mem_cons]
    split <;> grind

theorem right (t top : Nat) (bound : t ≤ top) (zs : List Nat) :
    (above t top zs = top ∨ above t top zs ∈ zs) ∧ t ≤ above t top zs ∧
    ∀ z ∈ zs, t ≤ z → above t top zs ≤ z := by
  induction zs with
  | nil => simp [above,bound]
  | cons z zs ih =>
    simp only [above, List.mem_cons]
    split <;> grind

/-- The same two forecasts, computed from the union of all lists,
work simultaneously for every bracket containing the group's date. -/
theorem stab (t top : Nat) (bound : t ≤ top) (zs : List Nat)
    (l r z : Nat) (date : l < t ∧ t < r) (hit : z ∈ zs)
    (inside : l < z ∧ z < r) :
    (l < below t zs ∧ below t zs < r) ∨
    (l < above t top zs ∧ above t top zs < r) := by
  obtain ⟨_,lo,a⟩ := left t zs
  obtain ⟨_,hi,b⟩ := right t top bound zs
  have := a z hit
  have := b z hit
  omega

/-- One extra symbol for a missing neighbour, plus up to g lists
of 2^g offers each, can be coded in 2g bits for positive g. -/
theorem alphabet (g : Nat) (pos : 0 < g) :
    g * 2^g + 1 ≤ 2^(2*g) := by
  have h : g + 1 ≤ 2^g := Nat.lt_two_pow_self
  have e := Nat.mul_le_mul_right (2^g) h
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at e
  rw [Nat.two_mul]
  omega

theorem budget (n c b h counts small f : Nat)
    (forecasts : b * h ≤ 12*n + c)
    (cover : counts ≤ h + small)
    (progress : b * small ≤ 5*(b*f) + 73*n) :
    b * counts ≤ 5*(b*f) + 85*n + c := by
  have := Nat.mul_le_mul_left b cover
  rw [Nat.mul_add] at this
  omega

end LinearMatroid.BracketLists
