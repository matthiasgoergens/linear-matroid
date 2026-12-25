namespace LinearMatroid.CutObstruction

/-- Inside a uniform cut, a missed cheap outsider cannot coexist
with a selected expensive row. Counts refer only to the marked
labels of each type. -/
theorem crossing (rows cheap lost won load : Nat)
    (noPair : lost < rows → cheap ≤ won)
    (a : lost ≤ load) (b : won ≤ load) :
    min rows cheap ≤ load := by omega

theorem both (a b k s t : Nat) (ha : a ≤ k) (hb : b ≤ k)
    (p : min a (k-b) ≤ s) (q : min b (k-a) ≤ t) :
    min (a+b) (2*k-(a+b)) ≤ s+t := by omega

/-- Marks and accumulated load, including the edge above this node. -/
inductive Tree (k : Nat) : Nat → Nat → Prop where
  | leaf {m s} : m ≤ 1 → min m (2*k-m) ≤ s → Tree k m s
  | join {x y u v s} : Tree k x u → Tree k y v →
      min (x+y) (2*k-(x+y)) ≤ s → Tree k (x+y) (u+v+s)

theorem small {k m c : Nat} (t : Tree k m c) (h : m ≤ k) (d : Nat) :
    d*m + 1 ≤ c + 2^d := by
  induction t generalizing d with
  | @leaf m s leaf load =>
    have e : d + 1 ≤ 2^d := by
      induction d with
      | zero => decide
      | succ d ih => rw [Nat.pow_succ]; omega
    have := Nat.mul_le_mul_left d leaf
    omega
  | @join x y u v s _ _ load l r =>
    cases d with
    | zero => simp
    | succ d =>
      have a := l (by omega) d
      have b := r (by omega) d
      rw [Nat.succ_mul, Nat.mul_add, Nat.pow_succ]
      omega

/-- Descend until a subtree has between k/2 and k marks. -/
theorem obstruction {k m c : Nat} (t : Tree k m c) (half : k ≤ 2*m)
    (d : Nat) : d*k + 2 ≤ 2*(c + 2^d) := by
  induction t with
  | @leaf m s leaf load =>
    by_cases h : m ≤ k
    · have := small (Tree.leaf leaf load) h d
      have e := Nat.mul_le_mul_left d half
      rw [Nat.mul_left_comm d 2 m] at e
      omega
    have := Nat.two_pow_pos d
    rw [show k = 0 by omega, Nat.mul_zero]
    omega
  | @join x y u v s a b load l r =>
    by_cases h : x+y ≤ k
    · have := small (Tree.join a b load) h d
      have e := Nat.mul_le_mul_left d half
      rw [Nat.mul_left_comm d 2 (x+y)] at e
      omega
    by_cases z : k ≤ 2*x
    · have := l z
      omega
    have := r (by omega)
    omega

end LinearMatroid.CutObstruction
