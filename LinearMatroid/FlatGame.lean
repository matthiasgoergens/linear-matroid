import LinearMatroid.ReportGame
import LinearMatroid.StrictGame

/-! Transfer report experiments from the promised distribution.
All game values at nodes include the mass reaching that node. -/
namespace LinearMatroid.FlatGame
open ReportGame

/-- A cheap fallback on high-contamination nodes suffices. Even if
the original play continues, its entire future value is capped there. -/
theorem transfer {S : Type} {split : S → S → S → Prop}
    {pay fee : S → Rat} (safe : S → Prop) (V cap : S → Rat)
    (k : Rat) (pos : 0 ≤ k)
    (bound : ∀ s x, Play split pay fee s x → x ≤ cap s)
    (fallback : ∀ s, ¬ safe s → k * cap s ≤ V s)
    (leaf : ∀ s, safe s → k * pay s ≤ V s)
    (ask : ∀ s l r, safe s → split s l r →
      V l + V r ≤ V s + k * fee s)
    {s x} (p : Play split pay fee s x) : k*x ≤ V s := by
  induction p with
  | stop s =>
    by_cases a : safe s
    · exact leaf s a
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (bound s _ (.stop s)) pos)
        (fallback s a)
  | @ask s l r x y h pl pr il ir =>
    by_cases a : safe s
    · have := ask s l r a h
      grind
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (bound s _ (.ask h pl pr)) pos)
        (fallback s a)

/-- Good and bad probability masses g and b. The bad mass may
make every report wrong. Abstention is always available. -/
theorem safeLeaf (g b q e k V : Rat) (g0 : 0 ≤ g) (q0 : 0 ≤ q) (safe : 64*b ≤ g)
    (k0 : 0 ≤ k) (k1 : 2*k ≤ 1) (empty : 0 ≤ V)
    (play : g*q - 32*e - 31*b*q ≤ V) : k*(g*q - 64*e) ≤ V := by
  have := Rat.mul_le_mul_of_nonneg_right (show 62*b ≤ g by grind) q0
  have := Rat.mul_le_mul_of_nonneg_left (show g*q - 64*e ≤ 2*V by grind) k0
  have := Rat.mul_le_mul_of_nonneg_right k1 empty
  grind

theorem safeAsk (g b a t k : Rat) (a0 : 0 ≤ a) (g0 : 0 ≤ g)
    (safe : 64*b ≤ g) (price : 2*a ≤ k*t) : a*(g+b) ≤ k*(t*g) := by
  have := Rat.mul_le_mul_of_nonneg_left (show b ≤ g by grind) a0
  have := Rat.mul_le_mul_of_nonneg_right price g0
  grind

/-- u is the revenue per label on a bad order. The screen costs at
most u/130 per input label. k = u/128 works at the switch. -/
theorem switchPay (g b u bill n : Rat) (bad : g ≤ 64*b)
    (b0 : 0 ≤ b) (n0 : 0 ≤ n) (u0 : 0 ≤ u)
    (cost : 130*bill ≤ u) (c0 : 0 ≤ bill) :
    (u/128)*(n*g) ≤ n*(u*b - bill*(g+b)) := by
  have := Rat.mul_le_mul_of_nonneg_left bad u0
  have := Rat.mul_le_mul_of_nonneg_left bad c0
  have := Rat.mul_le_mul_of_nonneg_right cost b0
  have := Rat.mul_le_mul_of_nonneg_left
    (show u*g/128 ≤ u*b - bill*(g+b) by grind) n0
  grind

theorem revenue (q e a t c : Rat) (ok : 64*e+t*c ≤ q)
    (price : 2*a ≤ t) (c0 : 0 ≤ c) :
    q ≤ 2*(q - 32*e - a*c) := by
  have := Rat.mul_le_mul_of_nonneg_right price c0
  grind

/-- Contracting q labels consumes at most q units of the surplus. -/
theorem contract (n r q rc : Nat) (small : q ≤ n) (unit : rc ≤ q) :
    2*r - n ≤ q + (2*(r-rc) - (n-q)) := by omega

/-- A bad nonempty subset can be contracted away without losing
any positive surplus. -/
theorem clean (n r m s : Nat) (surplus : n < 2*r) (low : 2*s ≤ m)
    (sub : m ≤ n) : n-m < 2*(r-s) := by omega

/-- Direct sum followed by free extension up to capacity R. -/
theorem strict (x y z a b R : Nat) (left : x = 0 ∨ x < 2*a)
    (right : y = 0 ∨ y < 2*b) (pos : 0 < x+y+z)
    (room : x+y+z < 2*R) : x+y+z < 2*min (a+b+z) R := by omega

theorem width (n m r x y : Nat) (start : 2*r ≤ n+1)
    (card : y ≤ x) (part : x ≤ m) :
    2*(r+y) ≤ n+x+(m+1) := by omega

/-- Rearrange the first interacting outside prefix ahead of S.
Before the last outside label, rank was additive on both sides. -/
theorem rearrange (a b r s width : Nat) (lo : a ≤ 2*r)
    (hi : b ≤ 2*s) (budget : 2*(r+s) ≤ a+b+width) :
    2*r ≤ a+width ∧ 2*s ≤ b+width := by omega

end LinearMatroid.FlatGame
