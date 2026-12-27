import LinearMatroid.LayoutSlack
import LinearMatroid.LaminarScreen

/-! Bounding layout depth by a public rank excess and a hidden cover
of the losing labels. The weight order is expensive first. -/
namespace LinearMatroid.LoserCover
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type}

def hits (groups : List (Mask α)) (x : α) : Nat :=
  sizeOfMask (fun A => A x) groups

def load (groups : List (Mask α)) (xs : List α) (X : Mask α) : Nat :=
  (groups.map (fun A => sizeOfMask (fun x => X x ∧ A x) xs)).sum

theorem loadCons (groups : List (Mask α)) (x : α) (xs : List α) (X : Mask α) :
    load groups (x::xs) X = (if X x then hits groups x else 0) + load groups xs X := by
  induction groups with
  | nil => simp [load,hits,sizeOfMask,tally]
  | cons A gs ih =>
    simp only [load,hits,List.map_cons,List.sum_cons,sizeOfMask,tally] at *
    by_cases h : X x <;> simp [h] at * <;> omega

theorem capacity (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (groups : List (Mask α)) (ind : ∀ A ∈ groups, sizeOfMask A xs ≤ M.r A)
    (X : Mask α) : load groups xs X ≤ groups.length * M.r X := by
  induction groups with
  | nil => simp [load]
  | cons A gs ih =>
    let D : Mask α := fun x => X x ∧ A x
    have aux (ys : List α) :
        sizeOfMask D ys + tally (takeItem M A) ys ≤
        sizeOfMask A ys + tally (takeItem M D) ys := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons x t ht =>
        have a : D x → A x := And.right
        have b : takeItem M A x t → A x := And.left
        have c : D x → takeItem M A x t → takeItem M D x t :=
          restrict_take (fun _ => And.right)
        simp only [sizeOfMask,tally] at *
        grind
    have h := aux xs
    have eq (U : Mask α) : seen U xs = U := by funext y; simp [seen,full]
    rw [greedy_rank,greedy_rank,eq,eq] at h
    have l := LaminarScreen.rankMono M xs full (U := D) (V := X) (fun _ => And.left)
    have := ind A (by simp)
    specialize ih (fun B hb => ind B (by simp [hb]))
    rw [List.length_cons,Nat.succ_mul]
    change sizeOfMask D xs + load gs xs X ≤ _
    omega

def shortage (M : Rank α) (groups : List (Mask α)) (b : Nat) : List α → Nat
  | [] => 0
  | x::xs => (if pick M (fun _ => False) allItems x xs then 0 else b - hits groups x)
      + shortage M groups b xs

theorem covered (M : Rank α) (groups : List (Mask α)) (b : Nat)
    (xs : List α) (X : Mask α) :
    b * sizeOfMask X xs ≤ load groups xs X + shortage M groups b xs +
      b * inside M xs (fun _ => False) X allItems := by
  induction xs with
  | nil => simp [inside,tally,sizeOfMask]
  | cons x t ih =>
    rw [loadCons, shortage]
    simp only [inside,sizeOfMask,tally,Nat.mul_add] at ih ⊢
    by_cases h : X x <;> by_cases g : pick M (fun _ => False) allItems x t <;>
      simp [h,g] <;> omega

/-- Each losing label is covered b times, with a total shortage e.
Arbitrary overlapping independent sets may be used. -/
theorem depth (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (groups : List (Mask α)) (ind : ∀ A ∈ groups, sizeOfMask A xs ≤ M.r A)
    (X : Mask α) (b c e : Nat)
    (width : (groups.length+b) * M.r X ≤ b * sizeOfMask X xs + c)
    (short : shortage M groups b xs ≤ e) :
    b * deficit M xs (fun _ => False) X allItems ≤ c + e := by
  have := capacity M xs full groups ind X
  have := covered M groups b xs X
  rw [Nat.add_mul] at width
  unfold deficit
  rw [M.zero, Nat.zero_add, Nat.mul_sub]
  omega

/-- The public layout may use a larger ratio than the hidden cover.
No comparison search over the rational ratios is needed. -/
theorem transfer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (groups : List (Mask α)) (ind : ∀ A ∈ groups, sizeOfMask A xs ≤ M.r A)
    (X : Mask α) (a b u v k : Nat) (bp : 0 < b) (vp : 0 < v)
    (ratio : groups.length * v ≤ b * u)
    (width : (u+v) * M.r X ≤ v * (sizeOfMask X xs + k))
    (short : shortage M groups b xs ≤ b * a) :
    deficit M xs (fun _ => False) X allItems ≤ k + a := by
  have h : (groups.length+b) * M.r X ≤ b * sizeOfMask X xs + b * k := by
    have ratio' : v * (groups.length+b) ≤ b * (u+v) := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm v _,Nat.mul_comm v b]
      omega
    apply Nat.le_of_mul_le_mul_left _ vp
    rw [← Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm v b]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ratio') (by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ width)
  apply Nat.le_of_mul_le_mul_left _ bp
  rw [Nat.mul_add]
  exact depth M xs full groups ind X b _ _ h short

end
end LinearMatroid.LoserCover
