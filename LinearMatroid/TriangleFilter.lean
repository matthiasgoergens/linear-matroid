import LinearMatroid.ParkedExtrema
import LinearMatroid.HeavyExtrema
import LinearMatroid.UniformFilter

/-! A one-sided sample can leave arbitrarily many singleton violations. -/
namespace LinearMatroid.TriangleFilter
open LocalTimes TreeSpans
variable {α : Type} {M : Rank α} {w : α → Nat}

theorem capture (x second price maximum u j : Nat) (hit : x < second)
    (interval : second ≤ price ∧ price ≤ maximum)
    (probe : x < j → u ≤ j) (bound : j ≤ price)
    (sep : u = x ∨ ∃ c, x < c ∧ c ≤ j) : u ≤ maximum :=
  Nat.le_trans (UniformFilter.captured x price u j (by omega) probe bound sep) interval.2

/-- A retained challenger x spans b together with its cheap partners.
Thus the support of a later challenger y lies in the earlier closure. -/
theorem reject (xs : List α) (full : ∀ x, x ∈ xs) (x y b : α)
    (X Y : Mask α) (early : w x < w y)
    (cheap : ∀ z, X z → w z < w x)
    (later : ∀ z, Y z → w z < w y)
    (replace : spans M (add x X) b) (support : spans M (add b Y) y) :
    spans M (fun z => w z < w y) y := by
  have mem (z : α) (e : w z < w y) : spans M (fun t => w t < w y) z :=
    flat xs full (fun _ h => h) e rfl
  apply through xs full support
  rintro z (rfl|hz)
  · apply through xs full replace
    rintro u (rfl|hu)
    · exact mem _ early
    · exact mem _ (Nat.lt_trans (cheap _ hu) early)
  · exact mem _ (later _ hz)

theorem children (n r a z s : Nat) (rank : 131072*r ≤ n)
    (sample : 8*a ≤ n + 8*r) (miss : 32*z ≤ 5*n) (groups : s ≤ r) :
    3*(a+r+z+s) ≤ n := by omega

/-- Dense branch, with D the reciprocal rank threshold. -/
theorem dense (n D r h z w : Nat)
    (rank : n ≤ D*r)
    (few : 16*D*(D+1)^3*h ≤ n)
    (final : r ≤ w+h)
    (growth : w ≤ (D+1)^2*(D*h+z)) :
    n ≤ 2*D*(D+1)^2*z := by
  have a := Nat.mul_le_mul_left D final
  have b := Nat.mul_le_mul_left D growth
  grind


/-- A later challenger for b has an earlier challenger whose second
partner was already affordable. -/
theorem unlock (xs : List α) (full : ∀ x, x ∈ xs) (x y b c : α)
    (X : Mask α) (early : w x < w c) (late : w c < w y)
    (cheap : ∀ z, X z → w z < w x)
    (replace : spans M (add x (add c X)) b) :
    spans M (fun z => w z < w y) b := by
  have mem (z : α) (e : w z < w y) : spans M (fun t => w t < w y) z :=
    flat xs full (fun _ h => h) e rfl
  apply through xs full replace
  rintro z (rfl|rfl|h)
  · exact mem _ (Nat.lt_trans early late)
  · exact mem _ late
  · exact mem _ (Nat.lt_trans (cheap _ h) (Nat.lt_trans early late))

theorem effective (xs : List α) (full : ∀ x, x ∈ xs) (x y b : α)
    (X Y : Mask α) (early : w x < w y)
    (left : ∀ z, X z → spans M (fun t => w t < w x) z)
    (right : ∀ z, Y z → spans M (fun t => w t < w y) z)
    (replace : spans M (add x X) b) (support : spans M (add b Y) y) :
    spans M (fun z => w z < w y) y := by
  apply through xs full support
  rintro z (rfl|hz)
  · apply through xs full replace
    rintro u (rfl|hu)
    · exact flat xs full (fun _ h => h) early rfl
    intro g
    exact left u hu (Rank.smaller (fun _ h => Nat.lt_trans h early) g)
  exact right _ hz

theorem cross (start target pivot : Nat)
    (low : start < target) (maximal : target ≤ pivot) : start ≤ pivot := by omega

theorem fourChildren (n r a z s : Nat) (rank : 196608*r ≤ n)
    (sample : 8*a ≤ n + 8*r) (miss : 32*z ≤ 5*n) (groups : s ≤ 3*r) :
    3*(a+r+z+s) ≤ n := by omega

theorem fourDense (n D r h z w : Nat)
    (rank : n ≤ D*r)
    (few : 16*D*(D+1)^4*h ≤ n)
    (final : r ≤ w+h)
    (growth : w ≤ (D+1)^3*(D*h+z)) :
    n ≤ 2*D*(D+1)^3*z := by
  have a := Nat.mul_le_mul_left D final
  have b := Nat.mul_le_mul_left D growth
  grind

end LinearMatroid.TriangleFilter
