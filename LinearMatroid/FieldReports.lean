import Std

/-! Collision accounting for a random first coordinate.
Masses are integer counts of equally likely inputs, before normalisation. -/
namespace LinearMatroid.FieldReports

/-- With q = 2k and degree 3k−2, the top triangle of the last two
digit ranks loses even if the first digit is zero. -/
theorem triangle (k a b c : Nat) (pos : 0 < k)
    (hi : a+b < k) :
    3*k-2 < c + (2*k-1-a) + (2*k-1-b) := by omega

theorem tail (k : Nat) : (2*k)*(2*k) ≤ 4*(k*(k+1)) := by grind

/-- At depth j there are at most 2j old labels and 4j+1 new pairs.
w bounds the number of forms making any given pair collide. -/
theorem hazard (h j q w total live hit : Nat)
    (small : 4*h*h ≤ q) (early : j < h)
    (all : q*w ≤ total) (old : total ≤ live + 2*j*j*w)
    (fresh : hit ≤ (4*j+1)*w) : h*hit ≤ 2*live := by
  have a := Nat.mul_le_mul_right w small
  have b := Nat.mul_le_mul_right w (Nat.mul_le_mul (Nat.le_of_lt early) (Nat.le_of_lt early))
  have f := Nat.mul_le_mul_left h (Nat.le_trans fresh
    (Nat.mul_le_mul_right w (show 4*j+1 ≤ 4*h by omega)))
  grind

/-- Explore the tree up to the horizon or first collision. The
remaining indices are starting depth, mass, comparison bill and
mass of paths escaping the collision-free argument. -/
inductive Run (h : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop (d m) : Run h d m 0 0
  | cap (m) : Run h h m 0 m
  | ask {d l r x c f u v} (haz : h*x ≤ 2*(l+r+x))
      (left : Run h (d+1) l c u) (right : Run h (d+1) r f v) :
      Run h d (l+r+x) (l+r+x+c+f) (x+u+v)

theorem charge {h d m c a : Nat} (tree : Run h d m c a) :
    h*a ≤ 3*c+d*m := by
  induction tree with
  | stop => simp
  | cap => simp
  | @ask j l r x c f u v haz _ _ il ir =>
    have := Nat.zero_le (j*x)
    grind

/-- Good mass contributes nonpositive priced score even allowing
abstention. On bad mass each run may name s labels. -/
theorem price (h s c a q e : Nat) (bad : h*a ≤ 3*c)
    (risk : q ≤ 8*e+s*a) : h*q ≤ 8*h*e+3*s*c := by
  have := Nat.mul_le_mul_left h risk
  have := Nat.mul_le_mul_left s bad
  grind

end LinearMatroid.FieldReports
