import Std

/-! Two diagnostics for halving edge coverage by a symmetric minor. -/
namespace LinearMatroid.MinorHalf

/-- A prefix and suffix test cancels a fixed modular offset. -/
theorem signedTest (a b : Int) :
    a-b ≤ max a (-a) + max b (-b) := by omega

/-- If the same key moves from the first to the last side, both
predictions use the same offset. A capacity shortfall must be paid. -/
theorem shortfall (cap first last u z : Int)
    (hi : first ≤ u) (lo : 0 ≤ last) :
    let a := 2*cap-2*first-z
    let b := -2*last-z
    2*max 0 (cap-u) ≤ max a (-a) + max b (-b) := by
  dsimp
  omega

/-- In the extreme capacity profile with t high and t zero keys,
omit zero keys. For k selected nonzero keys, at most k²/4 edges
are counted twice and at least k-t keys pay a half-degree penalty. -/
theorem deficiency (k t d edges cost : Int)
    (inside : k ≤ 2*d-t) (rect : 4*edges ≤ k*k)
    (pay : 2*d*(k-t) ≤ 4*cost) (nonneg : 0 ≤ cost)
    (pos : 0 ≤ k) : 4*(edges-cost) ≤ t*t := by
  by_cases small : k ≤ t
  · have h := Int.mul_nonneg (show 0 ≤ t-k by omega) (show 0 ≤ t+k by omega)
    grind
  · have h := Int.mul_nonneg (show 0 ≤ k-t by omega)
      (show 0 ≤ 2*d-t-k by omega)
    grind

/-- With N = d², D an expected deficiency and g the mean middle
rank, combine the pure and balanced experiments in ratio 5 to 1. -/
theorem mix (N d D g δ h q P M : Rat)
    (pure : 2*q ≤ P) (loss : h ≤ P) (low : -q ≤ δ) (high : δ ≤ q)
    (deficit : 16*D ≤ N + d)
    (middle : N/2-D-h-max 0 (-δ) ≤ g)
    (test : 4*g-2*(N/2+δ)-N/2 ≤ M) :
    N-d ≤ 4*(M+5*P) := by
  rcases (show 0 ≤ -δ ∨ -δ ≤ 0 from Rat.le_total) with hδ|hδ
  · simp [Rat.max_def] at middle
    grind
  · simp [Rat.max_def] at middle
    grind

end LinearMatroid.MinorHalf

namespace LinearMatroid.MinorHalf

/-- The early and late opposite-side counts force either a long
constant interval or a large surviving capacity. All counts are
normalised by the degree. -/
theorem plateau (early late p q t u err gap : Rat)
    (first : early ≤ t + (1-t)*q + err)
    (last : 1-t-(1-t)*p-err ≤ late)
    (width : late-early ≤ u+p+q)
    (vol : u ≤ 1-gap)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    gap-2*t-2*err ≤ 2*(p+q) := by
  have h := Rat.mul_nonneg ht hp
  have j := Rat.mul_nonneg ht hq
  grind

/-- An ordered list of arbitrary length inserted into one plateau
gives the same observed answer: equality of the chosen key count
makes the order-dependent part common to every competitor in that
count class. -/
theorem sameChoice (a b x y : Int)
    (one : a+x ≤ b+x) (two : b+y ≤ a+y) : a = b := by omega

end LinearMatroid.MinorHalf
