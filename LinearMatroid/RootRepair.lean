import LinearMatroid.KeySeal
import LinearMatroid.FutureTrees

/-! Square-root volume charges. Clear common denominators before
applying the inequalities. A charge x on (u,v) satisfies x*x ≤ u*v. -/
namespace LinearMatroid.RootRepair

private theorem squareLe {x y : Nat} (h : x*x ≤ y*y) : x ≤ y := by
  apply Nat.le_of_not_gt
  intro e
  have := Nat.mul_lt_mul_of_lt_of_lt e e
  omega

theorem join {x y a b c d : Nat} (h : x*x ≤ a*b) (g : y*y ≤ c*d) :
    (x+y)*(x+y) ≤ (a+c)*(b+d) := by
  have am (r s : Nat) : 2*r*s ≤ r*r + s*s := by
    rcases Nat.le_total r s with e | e
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le e
      grind
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le e
      grind
  have aux := am (a*d) (c*b)
  have cross : 2*x*y ≤ a*d+c*b := by
    apply squareLe
    have := Nat.mul_le_mul h g
    grind
  grind

structure Bill where
  keys : Nat
  volume : Nat
  charge : Nat
  valid : charge * charge ≤ keys * volume

/-- Pool over outcomes or over all pending calls, even with dependent sizes. -/
theorem pool (xs : List Bill) :
    (xs.map Bill.charge).sum * (xs.map Bill.charge).sum ≤
      (xs.map Bill.keys).sum * (xs.map Bill.volume).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact join x.valid ih

theorem parity (x : Nat → Nat) (A n : Nat)
    (h : ∀ i, 2^i * x i ≤ A) :
    ((List.range n).map x).sum ≤ 2*A := by
  suffices aux : ((List.range n).map x).sum * 2^n + 2*A ≤ 2*A*2^n by
    exact Nat.le_of_mul_le_mul_right (by omega) (show 0 < 2^n from Nat.pow_pos (by decide))
  induction n with
  | zero => simp
  | succ n ih =>
    have step := h n
    rw [List.range_succ,List.map_append,List.sum_append,Nat.pow_succ]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    grind

/-- One of four parity combinations on the two thinning paths. -/
theorem grid (x : Nat → Nat → Nat) (A n m : Nat)
    (h : ∀ i j, 2^(i+j) * x i j ≤ A) :
    ((List.range n).map fun i => ((List.range m).map (x i)).sum).sum ≤ 4*A := by
  have row (i : Nat) : 2^i * ((List.range m).map (x i)).sum ≤ 2*A := by
    have t := parity (fun j => 2^i * x i j) A m (by
      intro j
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm j]
      exact h i j)
    have mul (l : List Nat) : 2^i * (l.map (x i)).sum =
        (l.map fun j => 2^i * x i j).sum := by
      induction l with
      | nil => simp
      | cons y ys ih => simp [Nat.mul_add, ih]
    rw [mul]
    exact t
  have := parity _ (2*A) n row
  omega

theorem discount (u v k z : Nat) (accuracy : 256^2*k ≤ v)
    (gridBound : z*z ≤ 128^2*(u*k)) :
    (2*z)*(2*z) ≤ u*v := by
  have := Nat.mul_le_mul_left u accuracy
  grind

/-- A large public penalty M*a need not be paid on every pass. -/
theorem hybrid (M a p x f r t first extra floor : Nat)
    (run : FutureTrees.Run (M*a) p x f r t)
    (mass : a*first ≤ p+extra+x)
    (later : M*r ≤ first + floor) :
    M*a*f ≤ 2*p+extra+a*floor+M*a*t := by
  have := FutureTrees.telescope run
  have := Nat.mul_le_mul_left a later
  grind

end LinearMatroid.RootRepair
