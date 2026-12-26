import LinearMatroid.IntervalFactor

/-! Channel cancellation and the distance obstruction in LONG_DETOURS.md. -/
namespace LinearMatroid.LongDetours
open IntervalFactor

/-- In one coordinate, C sends the helper unknowns to adjacent XORs,
using the right child's contribution as the boundary value. -/
def channel (r : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (b ^^ bs.headD r) :: channel r bs

def parity : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ parity bs

theorem cancel (r : Bool) (bs : List Bool) :
    parity (channel r bs) = (bs.headD r ^^ r) := by
  induction bs with
  | nil => cases r <;> rfl
  | cons b bs ih =>
    rw [channel,parity,ih]
    change ((b ^^ bs.headD r) ^^ (bs.headD r ^^ r)) = (b ^^ r)
    cases bs.headD r <;> cases r <;> cases b <;> rfl

def solve (r : Bool) : List Bool → List Bool
  | [] => []
  | v :: vs => (v ^^ (parity vs ^^ r)) :: solve r vs

theorem inverse (r : Bool) (bs : List Bool) :
    solve r (channel r bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [channel,solve,ih,cancel]
    cases bs.headD r <;> cases r <;> cases b <;> rfl

/-- The left output can be recovered from the left and helper inputs alone. -/
theorem noRight (l r b : Bool) (bs : List Bool) :
    ((l ^^ r) ^^ b) ^^ parity (channel r (b :: bs)) = l := by
  rw [cancel]
  change ((l ^^ r) ^^ b) ^^ (b ^^ r) = l
  cases l <;> cases r <;> cases b <;> rfl

/-- Cross terms of EF. Rows and columns are ordered L,R,U,T.
a,b are the last and first layer factors (zero on inactive layers). -/
theorem blocks (n : Nat) (l r a b : Vec n) (i j : Axis n) :
    let z := zero n
    let u := unit n i
    let v := unit n j
    let d := dot (n+1)
    d (l,z) (r,r) = dot n l r ∧ d (z,l) (r,z) = false ∧
    d (l,z) (b,z) = dot n l b ∧ d (z,l) (b,z) = false ∧
    d (z,a) (r,z) = false ∧ d (z,a) (r,r) = dot n a r ∧
    d (z,a) (b,z) = false ∧
    d (l,z) (z,v) = false ∧ d (z,l) (z,v) = dot n l v ∧
    d (u,u) (r,z) = dot n u r ∧ d (u,u) (r,r) = false ∧
    d (z,a) (z,v) = dot n a v ∧ d (u,u) (b,z) = dot n u b ∧
    (d (u,u) (z,v) = true ↔ i = j) := by
  simp [dot,zeros,axes]

inductive Walk : Nat → Nat → Nat → Prop
  | stop (i) : Walk i i 0
  | next {i j k n} (adj : i+1 = j ∨ j+1 = i) (tail : Walk j k n) : Walk i k (n+1)

theorem distance {i j n : Nat} (w : Walk i j n) : j ≤ i+n := by
  induction w with
  | stop => omega
  | next adj _ ih => omega

theorem obstruction {q n : Nat} (w : Walk 0 (2*q+1) n) (short : n ≤ 2*q) :
    False := by
  have := distance w
  omega

def forced : Nat → Nat
  | 0 => 0
  | h+1 => 2 * forced h + 2^h

theorem count (h : Nat) : 2 * forced h = h * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [forced,Nat.pow_succ,Nat.add_mul h,Nat.one_mul,← Nat.mul_assoc]
    omega

def pairs (q : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => 2 * pairs q h + (q+1)*2^h

theorem size (h q : Nat) : pairs q h = 2^h + (q+1)*forced h := by
  induction h with
  | zero => simp [forced,pairs]
  | succ h ih =>
    rw [pairs,ih,forced,Nat.pow_succ,Nat.mul_add (q+1),Nat.mul_left_comm (q+1) 2]
    omega

/-- The uncoloured one-cut recursion. -/
inductive Test : Nat → Nat → Prop
  | empty : Test 0 0
  | split {l r a b c w} : Test l a → Test r b → 2*l ≤ w → 2*r ≤ w →
      l+r+1 = w → c ≤ w → Test w (a+b+c)

theorem testBound {w n : Nat} (h : Test w n) (d : Nat) (small : w < 2^d) :
    n ≤ w*d := by
  induction h generalizing d with
  | empty => omega
  | @split l r a b c w _ _ hl hr sum cap il ir =>
    cases d with
    | zero => simp at small; omega
    | succ d =>
      rw [Nat.pow_succ] at small
      have left := il d (by omega)
      have right := ir d (by omega)
      have x := Nat.mul_le_mul_right d (show l+r ≤ w by omega)
      rw [Nat.add_mul] at x
      rw [Nat.mul_succ]
      omega

/-- Earliest centre c in the large ball also serves each neighbour.
The number p is the position of a competing centre. -/
theorem padding (j c p xc nc xp np : Nat)
    (near : xc+1 ≤ j) (stepC : nc ≤ xc+1) (stepP : xp ≤ np+1)
    (first : xp ≤ j+1 → c ≤ p) (eligible : np ≤ j) :
    nc ≤ j ∧ c ≤ p := by omega

/-- Clear denominators in the product of neighbourhood probabilities. -/
def prod (b : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod b start n * b (start+n)

theorem telescope (b : Nat → Nat) (r : Nat) :
    prod b 0 r * (b r * b (r+1)) = prod b 2 r * (b 0 * b 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [prod,prod,Nat.zero_add,show 2+r = r+1+1 by omega]
    calc
      _ = prod b 0 r * (b r * b (r+1)) * b (r+1+1) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

end LinearMatroid.LongDetours
