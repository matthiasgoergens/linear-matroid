import Std

/-! Potentials for rectangles in the gaps between anchor chains.
The strip is 0 < y-x < 2s after independent monotone reparametrisation. -/
namespace LinearMatroid.ChainBars

structure Box where
  l : Int
  r : Int
  b : Int
  t : Int
  lr : l < r
  bt : b < t

/-- Incompatible open witness boxes, oriented NW to SE. -/
def Before (u v : Box) := u.r ≤ v.l ∧ v.t ≤ u.b

theorem trans {u v w : Box} (a : Before u v) (b : Before v w) : Before u w := by
  unfold Before at *
  have := v.lr
  have := v.bt
  omega

theorem incompatible {u v : Box} {i j : Int} {f : Int → Int}
    (inc : ∀ x y, x < y → f x < f y) (h : Before u v)
    (a : i < u.r) (b : v.l < j) (c : u.b < f i) (d : f j < v.t) : False := by
  unfold Before at h
  have := inc i j (by omega)
  omega

def Inside (s : Int) (u : Box) := u.r < u.b ∧ u.t < u.l + 2*s
def Via (u v : Box) (x y : Int) := u.r < x ∧ x < v.l ∧ u.b < y ∧ y < v.t

/-- For boxes near the lower wall the bottom is a potential. -/
theorem low {s x y : Int} {u v : Box} (_a : Inside s u) (b : Inside s v)
    (p : u.t ≤ u.l+s) (q : v.t ≤ v.l+s)
    (d : Via u v x y) (out : y ≤ x ∨ x+2*s ≤ y) : u.b < v.b := by
  unfold Inside at *
  unfold Via at *
  have := u.lr
  have := u.bt
  have := v.lr
  omega

/-- For boxes near the upper wall the top is a potential. -/
theorem high {s x y : Int} {u v : Box} (a : Inside s u) (_b : Inside s v)
    (p : u.r+s ≤ u.b) (q : v.r+s ≤ v.b)
    (d : Via u v x y) (out : y ≤ x ∨ x+2*s ≤ y) : u.t < v.t := by
  unfold Inside at *
  unfold Via at *
  have := u.lr
  have := v.bt
  have := v.lr
  omega

theorem middle {s : Int} {u : Box} (p : u.l+s ≤ u.t) (q : u.b ≤ u.r+s) :
    ∃ z, u.l ≤ z ∧ z ≤ u.r ∧ u.b ≤ z+s ∧ z+s ≤ u.t := by
  refine ⟨max u.l (u.b-s), ?_⟩
  have := u.lr
  have := u.bt
  omega

/-- All keys are in the vertical interval, including those on a wall. -/
theorem separated {u v : Box} {i j : Int} (a : i ≤ u.t) (b : v.b ≤ j)
    (h : u.t < v.b) : i < j := by omega

/-- P-separated boxes meeting the same increasing curve. -/
theorem pierced {u v : Box} {i j : Int} {f : Int → Int}
    (inc : ∀ x y, x < y → f x < f y)
    (a : i ≤ u.r) (b : v.l ≤ j) (h : u.r < v.l) : f i < f j :=
  inc _ _ (by omega)

/-- The upper-side bottom and lower-side top keys can share a colour. -/
theorem across {u v : Box} {f : Int → Int} (inc : ∀ x y, x < y → f x < f y)
    (a : u.t < f u.l) (b : f v.r < v.b) (h : u.r < v.l) : u.t < v.b := by
  have := u.lr
  have := v.lr
  have := inc u.l v.r (by omega)
  omega

theorem loss {w k t r m s d : Nat} (hw : 0 < w) (a : t ≤ k) (b : r ≤ t)
    (c : m ≤ 4*((3*w-1)*r)) (e : d = t + m + s) :
    d ≤ s + (12*w-3)*k := by
  have h := Nat.mul_le_mul_left (3*w-1) (Nat.le_trans b a)
  have eq : 12*w-3 = 4*(3*w-1)+1 := by omega
  rw [eq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

end LinearMatroid.ChainBars
