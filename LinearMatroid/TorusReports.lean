import Std

/-! A square score gap isolates the translated pairs. The report count
below uses unnormalised masses on a truncated binary comparison tree. -/
namespace LinearMatroid.TorusReports

theorem score (v u : Int) :
    2*v*(v-u) + (u*u-v*v) = (v-u)*(v-u) := by grind

theorem priorRow (p v u a m : Int) (hv : 0 ≤ v) (hp : v < p)
    (hu : 0 ≤ u) (hq : u < p) (ne : v ≠ u)
    (lo : 0 ≤ a) (hi : a < m-p*p) :
    a < a + (2*v*(v-u)+(u*u-v*v)) ∧ a + (2*v*(v-u)+(u*u-v*v)) < m := by
  rw [score]
  have pos : 0 < (v-u)*(v-u) := by
    by_cases h : v < u
    · rw [← Int.neg_mul_neg (v-u) (v-u)]
      exact Int.mul_pos (by omega) (by omega)
    · exact Int.mul_pos (by omega) (by omega)
  have diff := Int.mul_pos (show 0 < p-(v-u) by omega) (show 0 < p+(v-u) by omega)
  have eq : (p-(v-u))*(p+(v-u)) = p*p-(v-u)*(v-u) := by grind
  omega

/-- w bounds the mass of each individual boundary or pair event.
The first index is remaining depth. A stop reports at most s labels.
At the horizon, charge every report. At a fork, charge both endpoints
of the comparison if it hits a hidden pair. -/
inductive Counts (s w : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {h m a} (bound : a ≤ s*w) : Counts s w h m 0 a
  | cut {m a} (bound : a ≤ s*m) : Counts s w 0 m 0 a
  | fork {h m n c d a b e} (hit : e ≤ 2*w)
      (l : Counts s w h m c a) (r : Counts s w h n d b) :
      Counts s w (h+1) (m+n) (m+n+c+d) (a+b+e)

theorem charge {s w h m c a : Nat} (tree : Counts s w h m c a) :
    ∀ d : Nat, (h+d)*(a+2*w) ≤ s*(d*m+c) + (h+d)*((s+2)*2^h*w) := by
  induction tree with
  | @stop h m a bound =>
    intro d
    have x : 1 ≤ 2^h := Nat.two_pow_pos h
    have y := Nat.mul_le_mul_right w (Nat.mul_le_mul_left (s+2) x)
    have z := Nat.mul_le_mul_left (h+d) (show a+2*w ≤ (s+2)*2^h*w by
      rw [Nat.mul_one] at y
      rw [Nat.add_mul s 2 w] at y
      omega)
    omega
  | @cut m a bound =>
    intro d
    have := Nat.mul_le_mul_left d bound
    grind
  | @fork h m n c f a b e hit l r il ir =>
    intro d
    have x := il (d+1)
    have y := ir (d+1)
    -- Reserve one node charge by subtracting it at each child.
    have z := Nat.mul_le_mul_left (h+1+d) hit
    rw [Nat.pow_succ]
    grind

end LinearMatroid.TorusReports
