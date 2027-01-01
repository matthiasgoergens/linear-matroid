import Std

/-! Two complete cross-part graphs link arbitrary bipartite graphs.
Start with maximum matchings in both children. One gain may require
breaking one old edge. The same accounting works for every threshold. -/
namespace LinearMatroid.SignatureJoin

/-- a,b are unmatched row and column counts on the left, c,d on
the right. m,n are the sizes of the child matchings. -/
structure Plan (a b c d m n : Nat) where
  forward : Nat
  reverse : Nat
  breakLeft : Nat
  breakRight : Nat
  available : breakLeft ≤ m ∧ breakRight ≤ n
  free : forward ≤ a ∧ forward ≤ d ∧ reverse ≤ b ∧ reverse ≤ c
  enough : breakRight ≤ a - forward ∧ breakRight ≤ b - reverse ∧
    breakLeft ≤ c - reverse ∧ breakLeft ≤ d - forward

variable {a b c d m n : Nat}

def merge (a b c d m n : Nat) : Plan a b c d m n where
  forward := min a d
  reverse := min b c
  breakLeft := min m (min (c-b) (d-a))
  breakRight := min n (min (a-d) (b-c))
  available := by omega
  free := by omega
  enough := by omega

def size (p : Plan a b c d m n) :=
  m+n+p.forward+p.reverse+p.breakLeft+p.breakRight

/-- The number of rows, the number of columns, and the two bounds
obtained by counting the internal edges of one child and the vertices
of the opposite child suffice for optimality. -/
theorem maximum (z : Nat)
    (rows : z ≤ m+n+a+c) (cols : z ≤ m+n+b+d)
    (left : z ≤ m+2*n+c+d) (right : z ≤ n+2*m+a+b) :
    z ≤ size (merge a b c d m n) := by
  simp only [size,merge]
  omega

/-- At a fixed frontier the current matching has i internal pairs.
Track the total and a lower bound on the surviving internal count. -/
inductive Later : Nat → Nat → Nat → Prop
  | start (i : Nat) : Later i i i
  | grow {i s r p q : Nat} : Later i s r → q ≤ p → Later i (s+p) (r-q)

theorem combine (p : Plan a b c d m n) {i r : Nat} (h : Later i (m+n) r) :
    Later i (size p) (r-(p.breakLeft+p.breakRight)) := by
  have e : size p = (m+n)+(p.forward+p.reverse+p.breakLeft+p.breakRight) := by
    unfold size; omega
  rw [e]
  exact .grow h (by omega)

theorem retention {i s r : Nat} (h : Later i s r) : 2*i ≤ s+r := by
  induction h <;> omega

theorem separated {i s r slack : Nat} (h : Later i s r)
    (deficit : s ≤ i + slack) : s-r ≤ 2*slack := by
  have := retention h
  omega

/-- A layer of the weighted sum. Each separated pair splits at most
delta masks, and the sum of the level deficits pays for all such pairs. -/
theorem layer {i s r slack delta splits : Nat} (h : Later i s r)
    (deficit : s ≤ i + slack) (charge : splits ≤ delta*(s-r)) :
    splits ≤ delta*(2*slack) :=
  Nat.le_trans charge (Nat.mul_le_mul_left delta (separated h deficit))

/-- Summing thresholds, with repetition for integer weights. -/
theorem integrate (levels : List Nat) (delta : Nat)
    (pairs kept deficit splits : Nat → Nat) (total : Nat)
    (run : ∀ j ∈ levels, Later (pairs j) total (kept j))
    (bound : ∀ j ∈ levels, total ≤ pairs j + deficit j)
    (count : ∀ j ∈ levels, splits j ≤ delta*(total-kept j)) :
    (levels.map splits).sum ≤ delta*(2*(levels.map deficit).sum) := by
  induction levels with
  | nil => simp
  | cons j l ih =>
    have t := layer (run j (by simp)) (bound j (by simp)) (count j (by simp))
    specialize ih (fun a v => run a (by simp [v])) (fun a v => bound a (by simp [v]))
      (fun a v => count a (by simp [v]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add t ih

/-- Dyadic refinement. At finer levels unresolved pairs have already
been charged for their coarser portion of the distance. -/
def budget (n : Nat) (cross : Nat → Nat) : Nat → Nat
  | 0 => n
  | j+1 => 2 * budget n cross j + cross j

theorem dyadic (n : Nat) (cross : Nat → Nat) (a : Nat)
    (levelCost : ∀ j, cross j ≤ 2^j * a) (j : Nat) :
    2 * budget n cross j ≤ 2^j * (2*n + j*a) := by
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    have t := levelCost j
    rw [budget,Nat.succ_mul j a,Nat.pow_succ,← Nat.add_assoc,Nat.mul_add (2^j * 2),
      Nat.mul_right_comm (2^j) 2,Nat.mul_right_comm (2^j) 2]
    omega
end LinearMatroid.SignatureJoin
