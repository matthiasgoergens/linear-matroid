import Std

namespace LinearMatroid.ScanTotals

variable {I V : Type}

/-- A row describes its basis relative to one shared reference basis. -/
structure Change (V : Type) where
  plus : List V
  minus : List V

def cost (w : V → Nat) (xs : List V) : Int := (xs.map w).sum

def delta (w : V → Nat) (c : Change V) : Int :=
  cost w c.plus - cost w c.minus

private theorem permCost (w : V → Nat) {xs ys : List V} (p : xs.Perm ys) :
    cost w xs = cost w ys := by
  unfold cost
  induction p with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.map_cons, List.sum_cons] at *) <;> omega

def total (w : V → Nat) (a : I → Change V) (rows : List I) : Int :=
  cost w (rows.flatMap fun i => (a i).plus) -
  cost w (rows.flatMap fun i => (a i).minus)

private theorem step (w : V → Nat) (a : I → Change V) (i : I) (rows : List I) :
    total w a (i :: rows) = delta w (a i) + total w a rows := by
  simp [total, delta, cost]
  omega

private theorem compareRows (w : V → Nat) (a b : I → Change V) (rows : List I)
    (optimal : ∀ i ∈ rows, a i ≠ b i → delta w (a i) < delta w (b i)) :
    total w a rows ≤ total w b rows ∧
    (total w a rows = total w b rows → rows.map a = rows.map b) := by
  induction rows with
  | nil => simp [total]
  | cons i rows ih =>
    obtain ⟨le,eq⟩ := ih (fun j h => optimal j (by simp [h]))
    rw [step, step, List.map_cons, List.map_cons]
    by_cases e : a i = b i
    · rw [e]
      exact ⟨by omega, fun _ => by rw [eq (by omega)]⟩
    · have := optimal i (by simp) e
      exact ⟨by omega, fun _ => by omega⟩

/-- A decoder may take ANY feasible table with the transmitted totals.
Rows use canonical lists, so distinct rows represent different sets. -/
theorem decode (w : V → Nat) (a b : I → Change V) (rows : List I)
    (optimal : ∀ i ∈ rows, a i ≠ b i → delta w (a i) < delta w (b i))
    (adds : (rows.flatMap fun i => (a i).plus).Perm
      (rows.flatMap fun i => (b i).plus))
    (drops : (rows.flatMap fun i => (a i).minus).Perm
      (rows.flatMap fun i => (b i).minus)) :
    rows.map a = rows.map b := by
  apply (compareRows w a b rows optimal).2
  unfold total
  rw [permCost w adds, permCost w drops]

/-- With K = 2^24 h, at most 4 ms / K bits for the large groups,
2 ms / K for the pilots and ms / K for the compressed tables,
apart from additive overhead. Variables clear common denominators. -/
theorem absorb (A C X Y Z D P : Nat)
    (bill : A ≤ P + 1024*C)
    (kept : C ≤ 3*(4*Y + X))
    (bits : 2^24 * Z ≤ 2^24 * P + 7*A)
    (information : Y ≤ 2*(D + Z)) :
    A ≤ 2^16 * (P + D + X) := by omega

end LinearMatroid.ScanTotals
