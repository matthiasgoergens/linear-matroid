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

namespace LinearMatroid.PivotTree

/-- Each ancestor adds a sibling of capacity b, two private labels and
one quota slot. The count outside the untouched subtree can exceed
the increase in quota by at most the number of ancestors. -/
def ancestorCap (c : Nat) : List Nat → Nat
  | [] => c
  | b :: bs => ancestorCap c bs + b + 1

def outside : List Nat → Nat
  | [] => 0
  | b :: bs => outside bs + b + 2

theorem slack (c : Nat) (bs : List Nat) :
    ancestorCap c bs + bs.length = c + outside bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [ancestorCap, List.length_cons, outside]; omega

theorem cap_height (j : Nat) : j ≤ cap j := by
  induction j with
  | zero => decide
  | succ j ih => rw [cap]; omega

theorem stays_positive (j used : Nat) (bs : List Nat)
    (top : bs.length < j) (independent : used ≤ outside bs) :
    used < ancestorCap (cap j) bs := by
  have := slack (cap j) bs
  have := cap_height j
  omega

/-- Only bill the first k levels. -/
def topLevels : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | k+1, j+1 => size (j+1) :: (topLevels k j ++ topLevels k j)

theorem topLevels_mass (k h : Nat) (fit : k ≤ h) :
    k * size h ≤ 2 * (topLevels k h).sum := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      have bound := ih h (by omega)
      have large := (binding h).2
      have := cap_height h
      rw [topLevels, List.sum_cons, List.sum_append, Nat.succ_mul, size,
          Nat.mul_add, Nat.mul_left_comm k 2]
      omega

theorem topLevels_lower (h k : Nat) (bs : List Batch) (fit : k ≤ h)
    (cover : (bs.flatMap Batch.hits).Perm (topLevels k h)) :
    k * size h ≤ 4 * bill bs := by
  have a := budget bs
  rw [perm_sum cover] at a
  have := topLevels_mass k h fit
  omega

end LinearMatroid.PivotTree
