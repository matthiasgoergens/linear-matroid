import Std

/-! Prefix deficits constrain sorting by projection onto a path.
Indices in this file are zero based. -/
namespace LinearMatroid.PortSorting

/-- At every cut the old low and high penalties cannot both be large.
Each may fall by at most u during preprocessing. -/
theorem cut (a b lo hi d u : Nat) (del : a ≤ lo + u)
    (con : b ≤ hi + u) (deficit : min lo hi ≤ d) :
    a ≤ d + u ∨ b ≤ d + u := by omega

/-- Some early columns contribute independent missing diagonal coordinates.
The others project to a binary rectangle of rank at least k/8 for k ≥ 16. -/
theorem early (x y a r D : Nat) (low : a ≤ D) (direct : x ≤ a)
    (dense : r ≤ a) (rectangle : 16 ≤ y → y ≤ 8*r) :
    x + y ≤ 9*D + 15 := by
  by_cases h : 16 ≤ y
  · have := rectangle h
    omega
  · omega

/-- At an off-path branch both anchor majorities are outside.
Choose the actual prefix cutting its indices in half. -/
theorem branch (early late K : Nat)
    (half : early ≤ late ∧ late ≤ early+1)
    (test : early ≤ K ∨ late ≤ K) : early + late ≤ 2*K+1 := by omega

/-- A layout prefix ends inside one group of tied projections. At the
previous whole-group boundary the late-on-left count is no larger than
the early-on-right count. -/
theorem inside (a b skipped added K : Nat)
    (equal : a = b + skipped)
    (test : a ≤ K ∨ b ≤ K) (small : added ≤ 3*(2*K+1)) :
    b + added ≤ 7*K + 3 := by omega

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *; omega
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons,List.sum_cons]
      omega

/-- A label contributes once for every prefix lying between its two ranks. -/
def apart (i j k : Nat) := if i < k ↔ j < k then 0 else 1

theorem interval (i j n : Nat) :
    total (List.range n) (apart i j) = (n-(i+1)-(n-(j+1))) + (n-(j+1)-(n-(i+1))) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,apart]
    split <;> omega

theorem footrule {α : Type} (xs : List α) (p q : α → Nat) (n K : Nat)
    (bound : ∀ x, p x < n ∧ q x < n)
    (cross : ∀ k, total xs (fun x => apart (p x) (q x) k) ≤ K) :
    total xs (fun x => p x - q x + (q x - p x)) ≤ n*K := by
  have eq : (fun x => p x - q x + (q x - p x)) =
      fun x => total (List.range n) (apart (p x) (q x)) := by
    funext x
    rw [interval]
    have := bound x
    omega
  rw [eq, transpose xs (List.range n) (fun x => apart (p x) (q x))]
  suffices ∀ ys : List Nat, total ys (fun k => total xs (fun x => apart (p x) (q x) k))
      ≤ ys.length*K by simpa using this (List.range n)
  intro ys
  induction ys with
  | nil => simp [total]
  | cons k t ih =>
    rw [List.length_cons,Nat.succ_mul]
    have := cross k
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

/-- At a path vertex a is the proposed count on earlier labels, x
the current membership bit, and r the full rank. Both boundary bits
are zero. Each edge deduction is paid on its left endpoint. -/
def bill (z : Bool) (r : Int) := if z then r else 0

theorem localCost (a x r cost : Int) (l h : Bool)
    (none : l = false → h = false → x ≤ cost)
    (left : l = true → h = false → a+x ≤ cost)
    (right : l = false → h = true → r-a ≤ cost)
    (full : l = true → h = true → cost ≥ r) :
    cost - bill h r ≥ x + bill l a - bill h (a+x) := by
  cases l <;> cases h <;> simp [bill] at * <;> omega

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem pathBound (a cost : Nat → Int) (bit : Nat → Bool) (n : Nat)
    (start : a 0 = 0) (finish : bit n = false)
    (localBound : ∀ i, i < n → cost i ≥
      a (i+1) - a i + bill (bit i) (a i) - bill (bit (i+1)) (a (i+1))) :
    sumTo cost n ≥ a n := by
  have aux (k : Nat) (hk : k ≤ n) :
      sumTo cost k ≥ a k - bill (bit k) (a k) := by
    induction k with
    | zero => simp [sumTo,start,bill]
    | succ k ih =>
      rw [sumTo]
      have := ih (by omega)
      have := localBound k hk
      omega
  simpa [finish,bill] using aux n (Nat.le_refl _)
end LinearMatroid.PortSorting
