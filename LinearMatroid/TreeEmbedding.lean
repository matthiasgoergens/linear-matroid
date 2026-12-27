import Std

/-! Binary elimination in the opposite-half tree construction. -/
namespace LinearMatroid.TreeEmbedding

abbrev V (α : Type) := α → Bool
def add (x y : V α) : V α := fun i => x i ^^ y i
def zero : V α := fun _ => false

/-- Auxiliary columns have the form (B z,z). They are independent and
their span is exactly the kernel of this map. -/
def project (B : V β → V α) (x : V α) (z : V β) := add x (B z)

theorem kernel (B : V β → V α) (x : V α) (z : V β) :
    project B x z = zero ↔ x = B z := by
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simp only [project, add, zero] at e
    cases a : x i <;> cases b : B z i <;> simp_all
  · intro e
    subst x
    funext i
    simp [project,add,zero]

theorem eliminate (B : V β → V α)
    (lin : ∀ u v, B (add u v) = add (B u) (B v))
    (C : V γ → V β) (x : V α) (y : V γ) (z : V β) :
    project B (add x (B z)) (add (C y) z) = add x (B (C y)) := by
  unfold project
  rw [lin]
  funext i
  simp only [add]
  cases x i <;> cases B z i <;> cases B (C y) i <;> rfl

/-- Parities of leaf pairs are unchanged by adding the same bit
to both entries. The broadcast depends only on these parities. -/
def parity (x : V (α × Bool)) : V α := fun i => x (i,false) ^^ x (i,true)
def transform (F : V α → V α) (x : V (α × Bool)) : V (α × Bool) :=
  fun p => x p ^^ F (parity x) p.1

theorem preserved (F : V α → V α) (x : V (α × Bool)) :
    parity (transform F x) = parity x := by
  funext i
  change ((x (i,false) ^^ F (parity x) i) ^^ (x (i,true) ^^ F (parity x) i)) = _
  change _ = (x (i,false) ^^ x (i,true))
  cases x (i,false) <;> cases x (i,true) <;> cases F (parity x) i <;> rfl

theorem involution (F : V α → V α) (x : V (α × Bool)) :
    transform F (transform F x) = x := by
  funext p
  change ((x p ^^ F (parity x) p.1) ^^ F (parity (transform F x)) p.1) = _
  rw [preserved]
  simp

theorem unionBit (a b : Bool) : (a ^^ b ^^ (a && b)) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Each half has 2^h leaves. A node of height b receives at most
b charges from mutual incidences. -/
def charges : Nat → Nat
  | 0 => 0
  | h+1 => 2*charges h + (h+1)

theorem chargeSum (h : Nat) : charges h + h + 2 = 2*2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [charges, Nat.pow_succ]; omega

/-- At most two sibling subtrees of the same height are needed per
edge in the two halves, with rounding to powers of two. -/
theorem room (r c e left right half : Nat)
    (l : left ≤ 2*c + 4*e + r) (q : right ≤ 4*r + 4*e + c)
    (round : half ≤ 2 * max 1 (max left right)) :
    half ≤ 8 * max 1 (r+c+e) := by omega

end LinearMatroid.TreeEmbedding
