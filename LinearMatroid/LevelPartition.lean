import Std

/-! Total partitions on a product distribution. A list records, in a
common denominator d, the null and planted sizes of each projection.
Omit the guessed coordinate, absorbing its null size into scale. -/
namespace LinearMatroid.LevelPartition

abbrev Row := Nat × Nat

def volume (xs : List Row) := (xs.map Prod.fst).prod

/-- Sum of the masses under planting at each unguessed coordinate. -/
def misses : List Row → Nat
  | [] => 0
  | x :: xs => x.2 * volume xs + x.1 * misses xs

def small (b d : Nat) (xs : List Row) :=
  (xs.filter (fun x => b * x.1 ≤ d)).length

theorem thin (b d : Nat) (xs : List Row) (bounded : ∀ x ∈ xs, x.1 ≤ d) :
    b ^ small b d xs * volume xs ≤ d ^ xs.length := by
  induction xs with
  | nil => simp [small,volume]
  | cons x xs ih =>
    have h := ih (fun y hy => bounded y (by simp [hy]))
    have hx := bounded x (by simp)
    simp only [List.length_cons,Nat.pow_succ,volume,List.map_cons,List.prod_cons,small,
      List.filter_cons] at *
    split
    · simp only [List.length_cons,Nat.pow_succ]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h (by exact of_decide_eq_true (by assumption) : b*x.1 ≤ d))
    · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h hx)

theorem thick (b d : Nat) (xs : List Row)
    (close : ∀ x ∈ xs, d < b * x.1 → 3*x.1 ≤ 4*x.2) :
    3 * xs.length * volume xs ≤ 4 * misses xs + 3 * small b d xs * volume xs := by
  induction xs with
  | nil => simp [misses]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_left x.1 (ih (fun y hy => close y (by simp [hy])))
    simp only [misses,small,List.filter_cons,List.length_cons,volume,List.map_cons,
      List.prod_cons] at *
    split
    · simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at *
      omega
    · next hx =>
      have z := Nat.mul_le_mul_right (xs.map Prod.fst).prod
        (close x (by simp) (by simpa using hx))
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at *
      omega

/-- Each cell either pays in misses or contributes at most b^(-k)
of the null mass. Multiply through by b^k. -/
theorem cell (b d k : Nat) (hb : 1 ≤ b) (xs : List Row) (size : xs.length = 4*k)
    (bounded : ∀ x ∈ xs, x.1 ≤ d)
    (close : ∀ x ∈ xs, d < b * x.1 → 3*x.1 ≤ 4*x.2) :
    b^k * (9*k * volume xs) ≤ b^k * (4 * misses xs) + 9*k * d^xs.length := by
  by_cases hs : k ≤ small b d xs
  · have h := Nat.le_trans (Nat.mul_le_mul_right (volume xs)
      (Nat.pow_le_pow_right hb hs)) (thin b d xs bounded)
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
  · have h := thick b d xs close
    have u := Nat.mul_le_mul_right (volume xs)
      (show 9*k + 3*small b d xs ≤ 3*xs.length by omega)
    rw [Nat.add_mul] at u
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 9*k * volume xs ≤ 4 * misses xs))
      (Nat.le_add_right _ _)

end LinearMatroid.LevelPartition
