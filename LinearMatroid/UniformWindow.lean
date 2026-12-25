import LinearMatroid.ShuffleBarrier

/-! Algebraic ingredients of the hidden-core reduction in UNIFORM_WINDOW.md. -/
namespace LinearMatroid.UniformWindow
open ShuffleBarrier

/-- Every middle set with r extension labels is a basis, whatever the core. -/
theorem middle (r a d : Nat) (h : r ≤ d) :
    padded r (4*r) (5*r) a d = 5*r := by unfold padded; omega

/-- For a prefix of length size ≤ 5r at most 5r-size labels are lost
even before the adversarial edits. -/
theorem nearPrefix (r a d base edits size : Nat)
    (many : 3*r ≤ 2*base) (small : 2*edits ≤ r)
    (contain : base ≤ d + edits + (5*r-size)) :
    padded r (4*r) size a d = min (5*r) size := by
  unfold padded
  omega

theorem tails (r size a d : Nat) (subset : size ≤ 4*r+2*a+d)
    (tail : size ≤ 4*r ∨ 6*r ≤ size) :
    padded r (4*r) size a d = min (5*r) size := by
  unfold padded
  omega

theorem force_core (r size a : Nat) (rank : a ≤ r) (card : a ≤ size) :
    padded r (4*r) (4*r+size) a 0 = 4*r+a :=
  recover r (4*r) size a rank card

/-- The correction branch has enough D mass and all entries lie in
the unit interval even if the hard branch is deterministic. -/
theorem correction (p h x : Rat) (near : 7 ≤ 16*p ∧ 16*p ≤ 9)
    (prob : 0 ≤ h ∧ h ≤ 1) (mix : 3*x = 4*p-h) :
    1/4 ≤ x ∧ x ≤ 3/4 ∧ h/4 + 3*x/4 = p := by grind

theorem enough (xs : List Rat) (bound : ∀ x ∈ xs, 1/4 ≤ x) :
    (xs.length : Rat) ≤ 4*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (by simp)
    specialize ih (fun y hy => bound y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons,Rat.natCast_add]
    grind

/-- A two-coordinate move inside a part keeps its total and every
original coordinate is the convex average of the endpoints. -/
theorem roundPair (a b l u : Rat) (ha : 0 < a ∧ a < 1)
    (hb : 0 < b ∧ b < 1) (low : l = if a ≤ 1-b then a else 1-b) (high : u = if 1-a ≤ b then 1-a else b) :
    0 < l ∧ 0 < u ∧ 0 ≤ a-l ∧ b+l ≤ 1 ∧ a+u ≤ 1 ∧ 0 ≤ b-u ∧
    (a-l = 0 ∨ b+l = 1) ∧ (a+u = 1 ∨ b-u = 0) ∧
    u*(a-l) + l*(a+u) = (l+u)*a ∧ u*(b+l) + l*(b-u) = (l+u)*b := by
  split at low <;> split at high <;> grind

end LinearMatroid.UniformWindow

namespace LinearMatroid.UniformWindow

/-- A fixed contraction and deletion alter a prefix on the remaining
labels by at most the total number removed. -/
theorem minorRank (R c x z : Nat) (cap : c ≤ R)
    (atPrefix : z = min R (c+x)) :
    z-c = min (R-c) x := by omega

theorem markovBase : 3^8 * 10^2 ≤ (9 : Nat)^2 * 2^13 := by decide

end LinearMatroid.UniformWindow
