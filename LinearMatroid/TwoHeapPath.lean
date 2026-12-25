import LinearMatroid.Cover

/-! Three-corner interpolation for alternating truncation paths.
x and y count cheap incoming winners and losers. -/
namespace LinearMatroid.TwoHeapPath

structure Form where
  a : Nat
  b : Nat
  c : Nat

def eval (f : Form) (x y : Nat) : Nat :=
  min (min (x+f.a) (x+y+f.b)) f.c

theorem start (x y w : Nat) (hx : x ≤ w) :
    eval ⟨0,0,w⟩ x y = x := by unfold eval; simp; omega

def meld (f : Form) (u : Nat) : Form := ⟨f.a+u,f.b+u,f.c+u⟩
def demote (f : Form) (k : Nat) : Form := ⟨f.a,f.b,min f.c k⟩
def promote (f : Form) (q t : Nat) : Form :=
  ⟨f.a+q,min (f.b+q) t,f.c+q⟩

theorem meld_eval (f : Form) (x y u : Nat) :
    eval (meld f u) x y = eval f x y + u := by
  unfold meld eval
  dsimp
  omega

theorem demote_eval (f : Form) (x y k : Nat) :
    eval (demote f k) x y = min (eval f x y) k := by
  unfold demote eval
  dsimp
  omega

theorem promote_eval (f : Form) (x y q t : Nat) :
    eval (promote f q t) x y = min (eval f x y + q) (x+y+t) := by
  unfold promote eval
  dsimp
  omega

theorem interpolate (f : Form) (x y w d : Nat) (hx : x ≤ w) (hy : y ≤ d) :
    eval f x y = min (min (x + eval f 0 d) (x+y + eval f 0 0)) (eval f w d) := by
  unfold eval
  omega

/-- Corner differences are a nested triple of bits. -/
theorem nested {α : Type} (M : Rank α) (A B C : Mask α) (x : α)
    (ab : Sub A B) (bc : Sub B C) :
    let bit := fun S => M.r (add x S) - M.r S
    bit C ≤ bit B ∧ bit B ≤ bit A ∧ bit A ≤ 1 := by
  have h := M.diminish x A B ab
  have i := M.diminish x B C bc
  have j := M.step x A
  dsimp
  omega

/-- A,U,V count the three nonzero patterns in this local prefix. -/
theorem compress (f : Form) (x y w d A U V q k : Nat)
    (hx : x ≤ w) (hy : y ≤ d)
    (b : eval f 0 0 = A+U+V)
    (a : eval f 0 d = q+A+U)
    (c : eval f w d = k+A) :
    eval f x y = min (min (x+U+q) (x+U+y+V)) k + A := by
  rw [interpolate f x y w d hx hy,b,a,c]
  omega

theorem legal (f : Form) (w d : Nat) (base : eval f 0 0 = 0) :
    eval f 0 d ≤ d ∧ eval f w d ≤ w + eval f 0 d := by
  unfold eval at *
  omega

end LinearMatroid.TwoHeapPath

namespace LinearMatroid.TwoHeapPath

theorem dualCap (r x y k : Nat) (lo : r ≤ x+y) (hi : y ≤ r) :
    x + min y k - min r k = min (x + y - r + (r-k)) x := by omega

theorem dualPromote (n r x y q : Nat) (lo : r ≤ x+y) (_hi : y ≤ n-x)
    (xn : x ≤ n) :
    x + min (y+q) (n-x) - min (r+q) n = min (x+y-r) (n-r-q) := by omega

theorem contractCap (r s k : Nat) (h : r ≤ s) :
    min s k - min r k = min (s-r) (k-r) := by omega

theorem contractPromote (r s c t q : Nat)
    (rc : r ≤ c) (rs : r ≤ s) (st : s ≤ r+t) :
    min (s+q) (c+t) - min (r+q) c = min (s-r+(q-(c-r))) t := by omega

end LinearMatroid.TwoHeapPath
