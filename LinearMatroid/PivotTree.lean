import Std

/-! Balanced binary quotas. The two private labels come after both
children. A scan pays for the subtree sizes it touches for the first time. -/
namespace LinearMatroid.PivotTree

def size : Nat → Nat
  | 0 => 0
  | h+1 => 2 * size h + 2

def cap : Nat → Nat
  | 0 => 0
  | h+1 => 2 * cap h + 1

def rank : Nat → Nat
  | 0 => 0
  | h+1 => min (cap (h+1)) (2 * rank h + 2)

theorem binding (h : Nat) : rank h = cap h ∧ size h = 2 * cap h := by
  induction h with
  | zero => decide
  | succ h ih => rw [rank, cap, size]; omega

theorem spare (h : Nat) : cap (h+1) = 2 * rank h + 1 := by
  rw [cap, (binding h).1]

def supports : Nat → List Nat
  | 0 => []
  | h+1 => size (h+1) :: (supports h ++ supports h)

theorem mass (h : Nat) : (supports h).sum + size h = h * (size h + 2) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [supports, List.sum_cons, List.sum_append, Nat.succ_mul, size,
        show 2 * size h + 2 + 2 = (size h + 2) + (size h + 2) by omega,
        Nat.mul_add h (size h + 2)]
    omega

/-- Newly hit supports lie on one descending chain starting inside
the scanned component. The next fits in one of the two children. -/
inductive Chain : Nat → List Nat → Prop
| nil (s) : Chain s []
| cons {s h xs} (fits : size (h+1) ≤ s) (rest : Chain (size h) xs) :
    Chain s (size (h+1) :: xs)

theorem scan {s xs} (hs : Chain s xs) : xs.sum ≤ 2 * (s-1) := by
  induction hs with
  | nil => simp
  | cons fits rest ih =>
    rw [List.sum_cons]
    rw [size] at fits ⊢
    omega

structure Batch where
  width : Nat
  hits : List Nat
  nested : Chain width hits

def bill (bs : List Batch) := (bs.map (fun b => b.width-1)).sum

theorem budget (bs : List Batch) :
    (bs.flatMap Batch.hits).sum ≤ 2 * bill bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := scan b.nested
    simp only [List.flatMap_cons, List.sum_append, bill, List.map_cons, List.sum_cons] at *
    omega

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

/-- Every support is billed on the first pivot inside it. The permutation
hypothesis records this coverage, independent of the order of visits. -/
theorem lower (h : Nat) (bs : List Batch)
    (cover : (bs.flatMap Batch.hits).Perm (supports h)) :
    h * (size h + 2) ≤ 2 * bill bs + size h := by
  have a := budget bs
  rw [perm_sum cover] at a
  rw [← mass]
  omega

end LinearMatroid.PivotTree
