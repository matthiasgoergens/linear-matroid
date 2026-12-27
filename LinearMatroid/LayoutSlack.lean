import LinearMatroid.LocalOrder

/-! Slack of a public cut under nested restriction and contraction. -/
namespace LinearMatroid.LayoutSlack
open Classical LocalOrder
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α)

def inside (A X D : Mask α) :=
  tally (fun x t => X x ∧ pick M A D x t) xs

def outside (A X D : Mask α) :=
  tally (fun x t => ¬ X x ∧ pick M A D x t) xs

def deficit (A X D : Mask α) :=
  M.r X - (M.r A + inside M xs A X D)

theorem balance (full : ∀ x, x ∈ xs) {A D : Mask α} (ad : Sub A D) (X : Mask α) :
    M.r A + (inside M xs A X D + outside M xs A X D) = M.r D := by
  have split (ys : List α) :
      inside M ys A X D + outside M ys A X D = tally (pick M A D) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [inside,outside,tally] at *
      by_cases h : X x <;> simp [h] <;> omega
  have eq : pool A D xs = D := by
    funext x
    simp [pool,seen,full,or_iff_right_of_imp (ad x)]
  rw [split,total,eq]

theorem restrictMore {C D : Mask α} (cd : Sub C D) {X : Mask α} (xc : Sub X C)
    (A : Mask α) : inside M xs A X D ≤ inside M xs A X C := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp : X x ∧ pick M A D x t → X x ∧ pick M A C x t :=
      fun h => ⟨h.1,xc x h.1,Rank.smaller
        (fun y u => Or.imp id (fun z => ⟨z.1,cd y z.2⟩) u) h.2.2⟩
    simp only [inside,tally] at *
    split <;> split <;> grind

theorem contractMore {A B : Mask α} (ab : Sub A B) (X D : Mask α) :
    outside M xs B X D ≤ outside M xs A X D := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp : ¬ X x ∧ pick M B D x t → ¬ X x ∧ pick M A D x t :=
      fun h => ⟨h.1,h.2.1,Rank.smaller (fun y u => Or.imp (ab y) id u) h.2.2⟩
    simp only [outside,tally] at *
    split <;> split <;> grind

/-- The same cut can only get tighter as its containing interval shrinks. -/
theorem nested (full : ∀ x, x ∈ xs) {A B X C D : Mask α}
    (ab : Sub A B) (bx : Sub B X) (xc : Sub X C) (cd : Sub C D) :
    deficit M xs B X C ≤ deficit M xs A X D := by
  have bc : Sub B C := fun x h => xc x (bx x h)
  have := balance M xs full bc X
  have := balance M xs full (A := A) (D := C) (fun x h => bc x (ab x h)) X
  have := contractMore M xs ab X C
  have := restrictMore M xs cd xc A
  unfold deficit
  omega

/-- The new winners introduced on the left by splitting at X. -/
theorem additions (full : ∀ x, x ∈ xs) {A X D : Mask α}
    (ax : Sub A X) (xd : Sub X D) :
    tally (fun x t => pick M A X x t ∧ ¬ pick M A D x t) xs =
      deficit M xs A X D := by
  have h (ys : List α) :
      tally (fun x t => pick M A X x t ∧ ¬ pick M A D x t) ys +
        inside M ys A X D = tally (pick M A X) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have imp : X x ∧ pick M A D x t → pick M A X x t :=
        fun v => ⟨v.1,Rank.smaller
          (fun y u => Or.imp id (fun z => ⟨z.1,xd y z.2⟩) u) v.2.2⟩
      have inc : pick M A X x t → X x := fun v => v.1
      simp only [inside,tally] at *
      split <;> split <;> split <;> grind
  have eq : pool A X xs = X := by
    funext x
    simp [pool,seen,full,or_iff_right_of_imp (ax x)]
  have r := total M A X xs
  rw [eq] at r
  have := h xs
  unfold deficit
  omega

end
end LinearMatroid.LayoutSlack

namespace LinearMatroid.LayoutSlack

/-- Sum over every possible offset. A gap of index i is cut just once. -/
def toll (gaps : List (Nat × Nat)) (s u : Nat) :=
  (gaps.map (fun g => if g.1 % s = u then g.2 else 0)).sum

theorem offsets (gaps : List (Nat × Nat)) {s : Nat} (pos : 0 < s) :
    ((List.range s).map (toll gaps s)).sum = (gaps.map Prod.snd).sum := by
  induction gaps with
  | nil => generalize List.range s = us; induction us <;> simp_all [toll]
  | cons g gs ih =>
    have one (m : Nat) :
        ((List.range m).map (toll (g::gs) s)).sum =
        ((List.range m).map (toll gs s)).sum + if g.1 % s < m then g.2 else 0 := by
      induction m with
      | zero => simp
      | succ m h =>
        rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append,h]
        simp only [toll,List.map_cons,List.sum_cons]
        simp only [List.map_nil,List.sum_nil]; split <;> split <;> split <;> omega
    rw [one,ih,ite_eq_left (Nat.mod_lt _ pos)]
    simp [Nat.add_comm]

/-- If the per-error rates at successive levels form a decreasing list,
choosing spacing at least rate squared times its successor pays at most one
unit per gap over the entire hierarchy. Here the successor means p+1. -/
def Coeff : List Nat → Rat
  | [] => 0
  | p::ps => 1 / (p : Rat) - 1 / ((p : Rat) + 1) + Coeff ps

theorem telescope (ps : List Nat) (lo : Nat) (pos : 0 < lo)
    (asc : (lo::ps).Pairwise (· < ·)) :
    Coeff (lo::ps) ≤ 1 / (lo : Rat) := by
  induction ps generalizing lo with
  | nil =>
    simp only [Coeff]
    have h : (0 : Rat) ≤ (lo : Rat) := by exact_mod_cast Nat.zero_le _
    have := Rat.inv_pos.mpr (show (0 : Rat) < (lo : Rat) + 1 by grind)
    simp only [Rat.div_def,Rat.one_mul]
    grind
  | cons p ps ih =>
    rw [List.pairwise_cons] at asc
    have lt := asc.1 p (by simp)
    have a := ih p (by omega) asc.2
    have b : (lo : Rat) + 1 ≤ (p : Rat) := by exact_mod_cast lt
    have h : (0 : Rat) ≤ (lo : Rat) := by exact_mod_cast Nat.zero_le _
    have t : 1 / (p : Rat) ≤ 1 / ((lo : Rat) + 1) := by
      have u : (0 : Rat) < (lo : Rat) + 1 := by grind
      have v : (0 : Rat) < p := by grind
      simp only [Rat.div_def,Rat.one_mul]
      apply Rat.le_of_mul_le_mul_right _ u
      rw [Rat.inv_mul_cancel _ (by grind)]
      have c := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (Rat.inv_pos.mpr v))
      rwa [Rat.inv_mul_cancel _ (by grind)] at c
    rw [Coeff]
    grind

end LinearMatroid.LayoutSlack
