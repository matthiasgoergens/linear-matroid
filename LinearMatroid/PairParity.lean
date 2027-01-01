import LinearMatroid.ParityGroups

/-! A single pair edge cannot be cancelled by functions of its endpoints
separately. We work with the four possible values after conditioning
on the orders of the unselected copies. -/
namespace LinearMatroid.PairParity
open ShuffleGame

def bit (x y a b : Bool) := ((x && y) ^^ a) ^^ b

/-- One of the four completions defeats either guess. -/
theorem rectangle (a₀ a₁ b₀ b₁ guess : Bool) :
    bit false false a₀ b₀ ≠ guess ∨ bit false true a₀ b₁ ≠ guess ∨
    bit true false a₁ b₀ ≠ guess ∨ bit true true a₁ b₁ ≠ guess := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases guess <;> decide

/-- Each of those four completions has mass at least the product
of the smallest surviving atom bounds. -/
theorem atom (p q u : Rat) (pos : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q) :
    u*u ≤ p*q :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hp pos)
    (Rat.mul_le_mul_of_nonneg_left hq (Rat.le_trans pos hp))

theorem bias (p u : Rat) (lo : u*u ≤ p) (hi : u*u ≤ 1-p) :
    -(1-2*u*u) ≤ 1-2*p ∧ 1-2*p ≤ 1-2*u*u := by grind

/-- Independent factors with both signs possible have a joint parity
bias bounded by the product of the one-factor bounds. -/
theorem decay (xs : List Rat) (u : Rat) (hu : 0 ≤ 1-2*u*u)
    (range : ∀ p ∈ xs, u*u ≤ p ∧ u*u ≤ 1-p) :
    let d := prod (fun _ : Rat => 1-2*u*u) xs;
    -d ≤ 1-2*ParityGroups.odd xs ∧ 1-2*ParityGroups.odd xs ≤ d := by
  simp only [ParityGroups.factor]
  induction xs with
  | nil => simp [prod]; grind
  | cons p ps ih =>
    obtain ⟨h1,h2⟩ := bias p u (range p (by simp)).1 (range p (by simp)).2
    specialize ih (fun q h => range q (by simp [h]))
    let v := prod (fun p => 1-2*p) ps
    let d := prod (fun _ : Rat => 1-2*u*u) ps
    change -d ≤ v ∧ v ≤ d at ih
    rw [prod,prod]
    have := Rat.mul_le_mul_of_nonneg_left ih.1 hu
    have := Rat.mul_le_mul_of_nonneg_left ih.2 hu
    by_cases s : 0 ≤ v
    · have := Rat.mul_le_mul_of_nonneg_right h1 s
      have := Rat.mul_le_mul_of_nonneg_right h2 s
      grind
    · have nn : 0 ≤ -v := by grind
      have := Rat.mul_le_mul_of_nonneg_right h1 nn
      have := Rat.mul_le_mul_of_nonneg_right h2 nn
      grind

/-- Comparing a partial solution followed by an exact residual solve
to the distributional cost of the full instance. -/
theorem record (r n c k loss : Rat)
    (hard : r*n-loss ≤ c+r*(n-k)) : r*k ≤ c+loss := by grind

/-- After removing repeated pairs and pairs incident to certified
bits, a greedy induced matching still has linear size for fixed b. -/
theorem packing (n b fixed spoiled live chosen : Nat)
    (few : 4*fixed ≤ n) (simple : 8*spoiled ≤ n)
    (left : n ≤ 2*(fixed+spoiled+live))
    (maximal : live ≤ 2*(1+b)*b*chosen) :
    n ≤ 16*(1+b)*b*chosen := by
  have eq : 16*(1+b)*b*chosen = 8*(2*(1+b)*b*chosen) := by grind
  omega

end LinearMatroid.PairParity
