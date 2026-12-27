import Std

/-! Integer-scaled local search for services of unequal description cost.
See LOCAL_LOAD.md. A ticket is an exchange with a requesting endpoint. -/
namespace LinearMatroid.LocalLoad
variable {α β : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem mono (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun x m => h x (by simp [m]))

theorem lin (xs : List α) (f g : α → Nat) (k : Nat) :
    total xs (fun a => k * f a + g a) = k * total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

variable (hit : α → β → Bool) (rs : List α) (w : α → Nat)
def bill (e : β) := total rs (fun r => if hit r e then w r else 0)

theorem double_count (xs : List β) :
    total xs (bill hit rs w) = total rs (fun r => xs.countP (hit r) * w r) := by
  induction xs with
  | nil =>
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [show total (r::rs) (fun r => [].countP (hit r) * w r) =
          total rs (fun r => [].countP (hit r) * w r) by
            simp only [total,List.map_cons,List.sum_cons,List.countP_nil,Nat.zero_mul,Nat.zero_add]]
      exact ih
  | cons x xs ih =>
    change bill hit rs w x + total xs (bill hit rs w) = _
    rw [ih]
    clear ih
    unfold bill total
    induction rs with
    | nil => simp
    | cons r rs ih =>
      cases h : hit r x <;> simp only [List.map_cons,List.sum_cons,List.countP_cons,h,
        Bool.false_eq_true,↓reduceIte,Nat.add_mul,Nat.zero_mul,Nat.one_mul] at ih ⊢ <;> omega

/-- The increase on adding a ticket, common denominator suppressed. -/
theorem increase (B : Nat) (e : β) :
    total rs (fun r => if hit r e then (B+1) * w r else w r) =
      total rs w + B * bill hit rs w e := by
  unfold bill total
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases h : hit r e <;> simp only [List.map_cons,List.sum_cons,h,Bool.false_eq_true,
      ↓reduceIte,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_zero] at ih ⊢ <;> omega

/-- Removing a ticket cannot improve reward minus four times mass. -/
theorem drop_bound (B D old new : Nat) (pos : 0 < B)
    (scale : new = (B+1) * old) (stable : 4 * (B * old) ≤ D) : 2 * new ≤ D := by
  have := Nat.le_mul_of_pos_left old pos
  rw [scale,Nat.add_mul,Nat.one_mul]
  omega

theorem cap (D w b x c : Nat) (positive : 0 < D) (cost : 0 < c)
    (scale : w * 2^(3*c) = D * 2^(b*x)) (low : 0 < x → 2*w ≤ D) :
    b*x < 3*c := by
  by_cases z : x = 0
  · simp [z]; omega
  have := low (by omega)
  apply Classical.byContradiction; intro h
  have a := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3*c ≤ b*x by omega))
  rw [← scale] at a
  have := Nat.le_of_mul_le_mul_right a (by exact Nat.two_pow_pos _)
  omega

/-- Large loads pay from ticket deletions. All other services pay
from the initial Kraft sum. Here u is D times 2^(-c). -/
theorem charge (D w u b x c : Nat)
    (scale : w * 2^(3*c) = D * 2^(b*x)) (initial : u * 2^c = D) :
    c*w ≤ b*(x*w) + u := by
  by_cases h : c ≤ b*x
  · have := Nat.mul_le_mul_right w h
    rw [Nat.mul_assoc] at this
    omega
  suffices c*w ≤ u by omega
  apply Nat.le_of_mul_le_mul_right (c := 2^(3*c)) _ (Nat.two_pow_pos _)
  rw [Nat.mul_assoc,scale,Nat.mul_left_comm,show 3*c = c + (c+c) by omega,
    Nat.pow_add,← Nat.mul_assoc u,initial,Nat.pow_add]
  exact Nat.mul_le_mul_left D (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem constant_le (xs : List β) (f : β → Nat) (D : Nat)
    (h : ∀ x ∈ xs, f x ≤ D) : total xs f ≤ xs.length * D := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h _ (by simp)) (ih fun y m => h y (by simp [m]))

theorem total_cost (xs : List β) (c u : α → Nat) (D b : Nat)
    (scale : ∀ r ∈ rs, w r * 2^(3*c r) = D * 2^(b*xs.countP (hit r)))
    (initial : ∀ r ∈ rs, u r * 2^(c r) = D)
    (stable : ∀ e ∈ xs, bill hit rs w e ≤ D) :
    total rs (fun r => c r * w r) ≤ b*(xs.length * D) + total rs u := by
  have h := mono rs (fun r => c r * w r)
    (fun r => b*(xs.countP (hit r)*w r) + u r)
    (fun r m => charge D _ _ _ _ _ (scale r m) (initial r m))
  rw [lin,← double_count] at h
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_left b
    (constant_le xs _ D stable)) (Nat.le_refl _))

/-- A service of good hit rate per unit cost exists when every
edge of a list carries enough mass. -/
theorem efficient (xs : List β) (c : α → Nat) (K : Nat)
    (rich : xs.length * total rs (fun r => c r * w r) <
      K * total xs (bill hit rs w)) :
    ∃ r ∈ rs, xs.length * c r < K * xs.countP (hit r) := by
  rw [double_count] at rich
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge _ rich
  clear rich
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have bound : K * xs.countP (hit r) ≤ xs.length * c r :=
      Nat.le_of_not_gt fun h => no ⟨r,by simp,h⟩
    have tail := ih fun ⟨s,m,h⟩ => no ⟨s,List.mem_cons_of_mem _ m,h⟩
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at tail ⊢
    exact Nat.add_le_add (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (w r) bound) tail

end LinearMatroid.LocalLoad
