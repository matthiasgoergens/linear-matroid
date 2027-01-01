import Std

/-! Identify the output labels with input labels by a fixed bijection.
A monotone, cardinality-preserving map close to the identity on average
is close on every input. Four masks suffice to witness this. -/
namespace LinearMatroid.StablePartners

variable {α : Type}
abbrev Bits (α : Type) := α → Bool

def mass (xs : List α) (p : Bits α) := (xs.filter p).length

def excess (W : Bits α → Bits α) (s : Bits α) : Bits α :=
  fun i => W s i && !(s i)

def part (a b : Bits α) : Bits α := fun i => a i && b i
def neg (a : Bits α) : Bits α := fun i => !(a i)
def flip (r s : Bits α) : Bits α := fun i => if r i then s i else !(s i)

theorem cover (xs : List α) (a b c : Bits α)
    (h : ∀ i, a i → b i ∨ c i) :
    mass xs a ≤ mass xs b + mass xs c := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    specialize h i
    simp only [mass,List.filter_cons] at *
    split <;> split <;> split <;> grind

theorem divide (xs : List α) (r s : Bits α) :
    mass xs r = mass xs (part r s) + mass xs (part r (neg s)) := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    simp only [mass,List.filter_cons] at *
    split <;> split <;> split <;> simp only [part,neg] at * <;> grind

structure Release (xs : List α) (W : Bits α → Bits α) : Prop where
  mono : ∀ a b : Bits α, (∀ i, a i → b i) → ∀ i, W a i → W b i
  size : ∀ a, mass xs (W a) = mass xs a

variable {xs : List α} {W : Bits α → Bits α}

theorem charge (h : Release xs W) (r s : Bits α)
    (away : ∀ i, W r i → r i = false) :
    mass xs (part r s) ≤ mass xs (excess W s) + mass xs (excess W (flip r s)) := by
  rw [← h.size (part r s)]
  apply cover
  intro i hi
  have a := h.mono (part r s) r (by simp [part] <;> grind) i hi
  have b := h.mono (part r s) s (by simp [part] <;> grind) i hi
  have c := h.mono (part r s) (flip r s) (by simp [part,flip] <;> grind) i hi
  cases e : s i <;> simp [excess,b,c,flip,away i a,e]

theorem uniform (h : Release xs W) (t s : Bits α)
    (r : Bits α) (hr : r = part t (neg (W t))) :
    mass xs r ≤ mass xs (excess W s) + mass xs (excess W (flip r s)) +
      (mass xs (excess W (neg s)) + mass xs (excess W (flip r (neg s)))) := by
  have away : ∀ i, W r i → r i = false := by
    intro i hi
    have ht := h.mono r t (by simp [hr,part] <;> grind) i hi
    simp [hr,part,neg,ht]
  rw [divide xs r s]
  exact Nat.add_le_add (charge h r s away) (charge h r (neg s) away)

/-- When the proposed output never toggles on this edge, one endpoint
must disagree with the free input bit. -/
theorem edge (lo hi : Bool) (same : lo = hi) :
    (lo && !false).toNat + ((!hi) && true).toNat = 1 := by
  subst hi
  cases lo <;> decide

/-- Total odd mass is q-2K and total degree-weighted mass is q. -/
theorem spectral (q k even odd first : Rat)
    (mass : even+odd = q) (overlap : even = 2*k)
    (degree : first+3*(odd-first) ≤ q) : q-first ≤ 3*k := by grind

end LinearMatroid.StablePartners
