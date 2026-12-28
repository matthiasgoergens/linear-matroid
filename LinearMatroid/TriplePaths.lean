import Std

/-! TRIPLE_PATHS.md. Integer losses over a finite uniform sample
space (repetitions allowed). One can take floors of total losses. -/
namespace LinearMatroid.TriplePaths

variable {α β : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem commute (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with
    | nil => simp [total]
    | cons y ys ih => simp [total] at *; exact ih
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons] at *; omega

private theorem bound (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : total xs f ≤ xs.length * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem term (xs : List α) (f : α → Nat) (a : α) (ha : a ∈ xs) :
    f a ≤ total xs f := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp ha with h | h
    · subst a; omega
    · exact Nat.le_add_left_of_le (ih h)

private theorem tangent (n z : Nat) :
    2^n * z + 2^n ≤ 2^n * n + 2^z := by
  by_cases h : z < n
  · rw [← Nat.mul_succ]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.mul_add, Nat.add_assoc, Nat.pow_add, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self)) _

private theorem integrate (xs : List α) (f : α → Nat) (n : Nat) :
    2^n * total xs f + xs.length * 2^n ≤
      xs.length * (2^n * n) + total xs (fun x => 2^(f x)) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.mul_add] at *
    have := tangent n (f x)
    omega

/-- A per-mask moment budget controls even a choice made after
observing the whole experiment. No independence of the choice. -/
theorem adaptive (worlds : List α) (masks : List β)
    (loss : α → β → Nat) (choose : α → β) (rows cols : Nat)
    (count : masks.length ≤ 2^rows)
    (valid : ∀ w ∈ worlds, choose w ∈ masks)
    (moment : ∀ b ∈ masks, total worlds (fun w => 2^(loss w b)) ≤
      worlds.length * 2^cols) :
    total worlds (fun w => loss w (choose w)) ≤ worlds.length * (rows + cols) := by
  have h := bound masks (fun b => total worlds (fun w => 2^(loss w b))) _ moment
  rw [commute] at h
  have e : total worlds (fun w => 2^(loss w (choose w))) ≤
      total worlds (fun w => total masks (fun b => 2^(loss w b))) := by
    clear h moment
    induction worlds with
    | nil => simp [total]
    | cons w ws ih =>
      exact Nat.add_le_add (term masks (fun b => 2^(loss w b)) _ (valid w (by simp)))
        (ih (fun v hv => valid v (by simp [hv])))
  have m := Nat.le_trans e (Nat.le_trans h (Nat.mul_le_mul_right _ count))
  rw [Nat.mul_left_comm, ← Nat.pow_add] at m
  have q := integrate worlds (fun w => loss w (choose w)) (rows + cols)
  rw [Nat.mul_left_comm worlds.length (2^(rows+cols)) (rows+cols)] at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := rows+cols))
  omega

def bill (k : Nat) (ds : List Nat) := total ds (fun d => min k d)

/-- If 3-k endpoints have been reserved, only degrees ≥ k need payment. -/
theorem charge (ds : List Nat) (k : Nat) :
    k * (ds.filter (fun d => decide (k ≤ d))).length ≤ bill k ds := by
  induction ds with
  | nil => simp [bill, total]
  | cons d ds ih =>
    by_cases h : k ≤ d <;>
      simp [bill, total, h, Nat.mul_succ] at * <;> omega

/-- Clear the denominators for density a/b and the cap k.
The output contains at most the forest list plus the paid columns. -/
theorem density (ds : List Nat) (k s u a b : Nat)
    (size : u ≤ s + (ds.filter (fun d => decide (k ≤ d))).length) :
    (b : Int) * ↑(k*s) - (a : Int) * ↑(k*s) - (a : Int) * ↑(bill k ds) ≤
      (b : Int) * ↑(k*s) - (a : Int) * ↑(k*u) := by
  have h := Nat.mul_le_mul_left k size
  rw [Nat.mul_add] at h
  have q := Nat.mul_le_mul_left a (Nat.le_trans h
    (Nat.add_le_add_left (charge ds k) (k*s)))
  rw [Nat.mul_add] at q
  simp only [← Int.natCast_mul]
  omega

end LinearMatroid.TriplePaths
