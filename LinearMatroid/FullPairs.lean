import LinearMatroid.UniversalPairs
import LinearMatroid.MaskTransport

/-! Finite inequalities for multiscale perfect matching in FULL_PAIRS.md.
The stochastic comparison and the LP existence theorems are external. -/
namespace LinearMatroid.FullPairs
open GaussianCut UniversalPairs
variable {α : Type}

def capAt (t x : Rat) := if t ≤ x then t else x

theorem clippedTriangle (x y z t : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (tri : z ≤ x+y) :
    capAt t z ≤ capAt t x + capAt t y := by
  unfold capAt; grind

/-- A dual price above the largest cost can be reduced by truncating
both shores at a complementary vertex cover of the excess price. -/
theorem clipDual (t c u v : Rat) (feas : t ≤ c+u+v)
    (a b : Rat) (ha : a ≤ u) (hb : b ≤ v) (eq : a+b = t-1) :
    0 ≤ u-a ∧ 0 ≤ v-b ∧ 1 ≤ c+(u-a)+(v-b) := by grind

/-- Every capped perfect matching pays the partial dual objective
plus the price of the unused slots. -/
theorem dualEdge (t u v c : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : t ≤ c + u + v) : t ≤ capAt t c + u + v := by
  unfold capAt; grind

theorem dualList (ps : List (α × α)) (u v : α → Rat) (c : α × α → Rat)
    (t : Rat) (ok : ∀ z ∈ ps, 0 ≤ u z.1 ∧ 0 ≤ v z.2 ∧ t ≤ c z + u z.1 + v z.2) :
    ps.length * t ≤ sm ps (fun z => capAt t (c z)) +
      sm ps (fun z => u z.1) + sm ps (fun z => v z.2) := by
  induction ps with
  | nil => simp [sm]; grind
  | cons z zs ih =>
    obtain ⟨a,b,h⟩ := ok z (by simp)
    have := dualEdge _ _ _ _ a b h
    have := ih (fun y hy => ok y (by simp [hy]))
    simp only [sm,List.map_cons,List.sum_cons,List.length_cons] at *
    grind

/-- A geometric grid including both endpoints covers all distances
above the noise threshold. Denominators can be cleared beforehand. -/
theorem level (t δ : Rat) (pos : 0 ≤ δ) (h : δ ≤ t) (L : Nat) (low : t ≤ 2^L * δ) :
    ∃ j ≤ L, t ≤ 2^j * δ ∧ 2^j * δ ≤ 2*t := by
  induction L with
  | zero => exact ⟨0,by omega,low,by simp at *; grind⟩
  | succ L ih =>
    by_cases e : t ≤ 2^L * δ
    · obtain ⟨j,a,b,c⟩ := ih e
      exact ⟨j,by omega,b,c⟩
    · exact ⟨L+1,by omega,low,by rw [Rat.pow_succ]; grind⟩

/-- Half of the designated copies suffice for the variance comparison.
Each copy has total variance 8u²/H. -/
theorem variance (δ u H live : Rat) (pos : 0 ≤ δ) (cover : δ ≤ 2*u)
    (size : 0 ≤ H) (remain : H ≤ 2*live) :
    H*δ^2 ≤ live*(8*u^2) := by
  have := Rat.mul_nonneg (show 0 ≤ 2*u-δ by grind) (show 0 ≤ 2*u+δ by grind)
  have := Rat.mul_nonneg size (show 0 ≤ 4*u^2-δ^2 by grind)
  have := Rat.mul_nonneg (show 0 ≤ 2*live-H by grind) (show 0 ≤ u^2 by
    have := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ u by grind); grind)
  grind

theorem levelCost (u H count : Rat) (hu : u ≤ 1) (hh : 1 ≤ H)
    (round : count*u ≤ 4*H+u) : count*u ≤ 5*H := by grind

/-- Prices and the error terms are in units of E max(0,N(0,1)).
For a partial matching, the unused slots pay the small-distance bill. -/
theorem finish (d m t cost offsets noise fallback cap dualSum : Rat)
    (size : m ≤ d) (rangeT : 0 ≤ t) (top : t ≤ 1)
    (dual : cost = m*t-dualSum)
    (lower : d*t ≤ cap + dualSum)
    (upper : cap ≤ offsets + noise + fallback)
    (small : 4*noise ≤ (d-m+1)*t) (rare : 4*fallback ≤ t) :
    cost ≤ offsets + 1/2 := by
  have := Rat.mul_nonneg (show 0 ≤ d-m by grind) rangeT
  grind
end LinearMatroid.FullPairs
