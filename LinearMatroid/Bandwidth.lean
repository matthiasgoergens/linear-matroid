import Std

/-! Metric and counting ingredients for BANDWIDTH.md. -/
namespace LinearMatroid.Bandwidth

variable {α : Type}

/-- Paths with length bounded by the last parameter. -/
inductive Reach (E : α → α → Prop) : α → α → Nat → Prop
  | stay (x k) : Reach E x x k
  | step {x y z k} : E x y → Reach E y z k → Reach E x z (k+1)

variable {E F : α → α → Prop} {x y z : α} {k l : Nat}

theorem join (a : Reach E x y k) (b : Reach E y z l) : Reach E x z (k+l) := by
  induction a with
  | stay y k =>
    suffices ∀ u v i, Reach E u v i → Reach E u v (k+i) from this _ _ _ b
    intro u v i p
    induction p with
    | stay => exact .stay _ _
    | step edge _ ih => exact .step edge ih
  | step edge _ ih =>
    rw [Nat.succ_add]
    exact .step edge (ih b)

theorem lift (r : Nat) (h : ∀ a b, E a b → Reach F a b r)
    (p : Reach E x y k) : Reach F x y (k*r) := by
  induction p with
  | stay => exact .stay _ _
  | step edge _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact join (h _ _ edge) ih

theorem extend (r : Nat) (edge : F x y) (common : α)
    (left : Reach F y common r) (right : Reach F common z r) :
    Reach F x z (r+r+1) :=
  .step edge (join left right)

/-- Any bandwidth layout of the reported subgraph transfers. -/
theorem layout (f : α → Nat) (w : Nat)
    (h : ∀ a b, F a b → f a ≤ f b + w)
    (p : Reach F x y k) : f x ≤ f y + k*w := by
  induction p with
  | stay => omega
  | step edge _ ih =>
    have := h _ _ edge
    rw [Nat.succ_mul]
    omega

theorem proxy (a b x y t : Nat) (order : a ≤ b)
    (left : x ≤ a+t) (right : b ≤ y+t) : x ≤ y + 2*t := by omega

/-- Scores are integer shifts minus rounded distances. -/
theorem boost (u v u' v' : Int) (a : u' ≤ u+1) (b : v ≤ v'+1)
    (win : v' ≤ u') : v < u+3 := by omega

theorem rounded (a i j u v : Nat)
    (near : i ≤ j+a) (left : u*a < i+a) (right : j ≤ v*a) :
    u ≤ v+1 := by
  apply Nat.le_of_not_gt
  intro high
  have := Nat.mul_le_mul_right a high
  rw [Nat.succ_mul,Nat.succ_mul] at this
  omega

/-- A ball of radius 4t cannot contain the endpoints of the
nonbacktracking ternary-rooted binary tree. -/
theorem growth (t : Nat) (pos : 0 < t) : 2*(1+8*t*t) < 3*2^(4*t) := by
  cases t with
  | zero => omega
  | succ t =>
    clear pos
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ 4 (t+1),Nat.pow_add]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
      omega

end LinearMatroid.Bandwidth
