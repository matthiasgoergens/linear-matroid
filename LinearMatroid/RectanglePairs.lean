import Std

/-! Local identities and size bounds for the rectangle construction. -/
namespace LinearMatroid.RectanglePairs

def change (x y u : Bool) := (x ^^ u, y ^^ u)

theorem invariant (x y u : Bool) :
    ((change x y u).1 ^^ (change x y u).2) = (x ^^ y) ∧
    change (change x y u).1 (change x y u).2 u = (x,y) := by
  cases x <;> cases y <;> cases u <;> decide

theorem difference (x y u v : Bool) :
    let a := change x y u
    let b := change y x v
    let z := x ^^ y ^^ u ^^ v
    (a.1 ^^ b.1, a.2 ^^ b.2) = (z,z) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem kernel (a b c d : Bool) :
    (a ^^ b, b ^^ c, c ^^ d, d ^^ a) = (false,false,false,false) ↔
    a = b ∧ b = c ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

structure Box where
  px : Nat
  py : Nat
  qy : Nat
  qx : Nat

def permits (a b : Box) : Bool × Bool :=
  (a.qx < b.qy && a.px < b.py, a.py < b.px && a.qy < b.qx)

-- The four group envelopes, numbered L,U,R,T.
def box : Fin 4 → Box
  | 0 => ⟨5,6,1,2⟩
  | 1 => ⟨0,7,3,4⟩
  | 2 => ⟨1,2,5,6⟩
  | 3 => ⟨3,4,0,7⟩

theorem ring : ∀ i j : Fin 4, permits (box i) (box j) =
    (i < 2 && j == i+1, 2 ≤ i && j == i+1) := by decide

def size : Nat → Nat
  | 0 => 1
  | h+1 => 2 * size h + 2 * 3^h

theorem loss (h : Nat) : 2 * (2 * size h + 3^h) + 4 * 2^h = 5 * (2 * 3^h) := by
  induction h with
  | zero => decide
  | succ h ih => rw [size, Nat.pow_succ, Nat.pow_succ]; omega

/-- Counts of rectangles and a guaranteed acyclic subset. The sum
constructor collects children before choosing one direction of bars. -/
inductive Layout : Nat → Nat → Prop
  | empty : Layout 0 0
  | add {n a m b} : Layout n a → Layout m b → Layout (n+m) (a+b)
  | bars {n a} (p q : Nat) : Layout n a → Layout (n+p+q) (a+max p q)

theorem half {n a} (t : Layout n a) : n ≤ 2*a := by
  induction t <;> omega

/-- Width, acyclic capacity and count in a piercing-point recursion. -/
inductive Cut : Nat → Nat → Nat → Prop
  | empty : Cut 0 0 0
  | node {w l r a b c n m s} : Cut l b n → Cut r c m →
      0 < w → 2*l ≤ w → 2*r ≤ w → b+c ≤ a → s ≤ a → Cut w a (n+m+s)

theorem levels {w a n} (t : Cut w a n) (d : Nat) (small : w < 2^d) :
    n ≤ a*d := by
  induction t generalizing d with
  | empty => omega
  | @node w l r a b c n m s _ _ pos hl hr cap hs il ir =>
    cases d with
    | zero => simp at small; omega
    | succ d =>
      rw [Nat.pow_succ] at small
      have left := il d (by omega)
      have right := ir d (by omega)
      have x := Nat.mul_le_mul_right d cap
      rw [Nat.add_mul] at x
      rw [Nat.mul_succ]
      omega

theorem budget {w a n} (t : Cut w a n) : n ≤ a*(w.log2+1) :=
  levels t _ Nat.lt_log2_self

end LinearMatroid.RectanglePairs
