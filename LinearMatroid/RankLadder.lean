import Std

/-! Ordered perturbations of submodular functions survive minimisation.
A rank ladder needs only the width left by the previous solve. -/
namespace LinearMatroid.RankLadder

variable {J V : Type}

/-- For each fibre, a lower bound attained by a witness. -/
def Minimum (proj : J → V) (cost : J → Int) (value : V → Int) :=
  (∀ x, value (proj x) ≤ cost x) ∧
  ∀ a, ∃ x, proj x = a ∧ value a = cost x

/-- The meet and join lift a comparable pair of visible inputs.
For instance J can be any union/intersection closed feasible domain. -/
theorem project (proj : J → V) (f h : J → Int) (F H : V → Int)
    (lo : Minimum proj f F) (hi : Minimum proj h H) (a b : V)
    (cross : ∀ x y, proj x = b → proj y = a →
      ∃ u v, proj u = a ∧ proj v = b ∧
        f u + f v ≤ f x + f y ∧ h u - f u ≤ h x - f x) :
    F b - F a ≤ H b - H a := by
  obtain ⟨x,hx,ex⟩ := hi.2 b
  obtain ⟨y,hy,ey⟩ := lo.2 a
  obtain ⟨u,v,hu,hv,p,q⟩ := cross x y hx hy
  have i := hi.1 u
  have j := lo.1 v
  rw [hu] at i
  rw [hv] at j
  omega

theorem range (proj : J → V) (f h : J → Int) (F H : V → Int)
    (lo : Minimum proj f F) (hi : Minimum proj h H)
    (d : Int) (osc : ∀ x y, (h x - f x) - (h y - f y) ≤ d)
    (a b : V) : (H b - F b) - (H a - F a) ≤ d := by
  obtain ⟨x,hx,ex⟩ := lo.2 b
  obtain ⟨y,hy,ey⟩ := hi.2 a
  have i := hi.1 x
  have j := lo.1 y
  rw [hx] at i
  rw [hy] at j
  have := osc x y
  omega

/-- At a refinement by factor t the new two count vectors
are confined to the old box measured in the new units. -/
theorem refineBand (q t a b c d : Int) (pos : 0 < q)
    (lower : q*t*a ≤ q*c) (mid : q*c ≤ q*d) (upper : q*d ≤ q*t*b) :
    t*a ≤ c ∧ c ≤ d ∧ d ≤ t*b := by
  rw [Int.mul_assoc] at lower upper
  exact ⟨Int.le_of_mul_le_mul_left lower pos,Int.le_of_mul_le_mul_left mid pos,
    Int.le_of_mul_le_mul_left upper pos⟩

/-- A strict fall in an integer marginal on either leaf face
costs at least one unit of the scale. -/
theorem bad (q a b d : Int) (pos : 0 < q) (fall : b < a) :
    q ≤ (d-q*b) - (d-q*a) := by
  have z := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega)
    (show 0 ≤ q by omega)
  rw [Int.mul_add, Int.mul_one] at z
  omega

/-- The two constant integral marginals force a nonzero slope
of the discrepancy at the centre, independently of offsets. -/
theorem slope (q a b : Int) (pos : 2 ≤ q) :
    1 ≤ q*(a-b)-1 ∨ q*(a-b)-1 ≤ -1 := by
  by_cases h : a ≤ b
  · have z := Int.mul_le_mul_of_nonneg_left (show a-b ≤ 0 by omega)
      (show 0 ≤ q by omega)
    rw [Int.mul_zero] at z
    omega
  · have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega)
      (show 0 ≤ q by omega)
    rw [Int.mul_one] at z
    omega

/-- Conditional fourth moment of a fair sign sum. -/
theorem fourth (z a : Int) :
    (z+a)^4 + (z-a)^4 = 2*(z^4 + 6*z^2*a^2 + a^4) := by grind

theorem momentStep (m v a : Int) (bound : m ≤ 3*v^2) :
    m + 6*v*a^2 + a^4 ≤ 3*(v+a^2)^2 := by
  have h : 0 ≤ a^4 := by
    rcases Int.le_total 0 (a*a) with hp|hn
    · have := Int.mul_nonneg hp hp
      grind
    · have := Int.mul_nonneg (show 0 ≤ -(a*a) by omega) (show 0 ≤ -(a*a) by omega)
      grind
  grind

end LinearMatroid.RankLadder
