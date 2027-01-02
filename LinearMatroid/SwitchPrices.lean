import LinearMatroid.LocalLoad

/-! Switch subsets force large prices even if the opposing vector can
put its entire budget on just one changed comparison. Integer units. -/
namespace LinearMatroid.SwitchPrices
open LocalLoad
variable {α : Type}

theorem cut (xs : List α) (v : α → Nat) (c : Nat) :
    xs.length*c ≤ (xs.filter (fun x => decide (v x < c))).length*c + total xs v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : v x < c
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul,total,List.map_cons,List.sum_cons] at *
      omega
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp only [List.length_cons,
        Nat.add_mul,Nat.one_mul,total,List.map_cons,List.sum_cons] at * <;> omega

theorem dot (xs : List α) (u v : α → Nat) (c : Nat)
    (low : ∀ x ∈ xs, v x ≤ c) :
    total xs (fun x => u x * v x) ≤ total xs u * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change u x * v x + total xs _ ≤ (u x + total xs u)*c
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (low x (by simp)))
      (ih fun y hy => low y (by simp [hy]))

/-- D units per missed winner. Only the subset of cheap edges is needed. -/
theorem force (xs : List α) (v : α → Nat) (D d m c : Nat)
    (pos : 0 < D) (room : 2*(d+m*c) ≤ xs.length*D)
    (cover : ∀ ys : List α, ys.Sublist xs → ∃ u : α → Nat, total ys u ≤ m ∧
      ys.length*D ≤ d + total ys (fun x => u x * v x)) :
    xs.length*c ≤ 2*total xs v := by
  let ys := xs.filter (fun x => decide (v x < c))
  obtain ⟨u,hu,h⟩ := cover ys (List.filter_sublist ..)
  have h1 := dot ys u v c (by
    intro x hx
    exact Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2))
  have h2 := Nat.mul_le_mul_right c hu
  have h3 : 2*ys.length ≤ xs.length := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    omega
  have h4 := Nat.mul_le_mul_right c h3
  rw [Nat.mul_assoc] at h4
  have h5 : xs.length*c ≤ ys.length*c + total xs v := cut xs v c
  omega

/-- Concatenation counts each edge once for disjoint matchings.
Use the pointwise sum of the menu as v. -/
theorem menu (blocks : List (List α)) (v : α → Nat) (s c L B : Nat)
    (each : ∀ xs ∈ blocks, s*c ≤ 2*total xs v)
    (budget : total blocks.flatten v ≤ L*B) :
    blocks.length*(s*c) ≤ 2*(L*B) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 budget)
  clear budget
  induction blocks with
  | nil => simp
  | cons xs rest ih =>
    have h := each xs (by simp)
    have g := ih (fun ys hy => each ys (by simp [hy]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatten_cons,total,
      List.map_append,List.sum_append,Nat.mul_add] at *
    omega

end LinearMatroid.SwitchPrices
