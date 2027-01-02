import LinearMatroid.BatchSpill

/-! Learning a separate unknown prefix in each colour. -/
namespace LinearMatroid.GroupCuts
open Classical LocalOrder Freeze Nomination Noisy SharedPadding BatchSpill
noncomputable section
variable {α : Type}

/-- Retiring any bits of the benchmark H can only reduce its total
Hamming error on the live minor. H need not be a basis. -/
theorem invariant (M : Rank α) (C D H : Mask α) (yes : Sub C H)
    (no : ∀ x, D x → ¬H x) (xs : List α) (full : ∀ x, x ∈ xs) :
    dist (fun x => H x ∧ allowed C D x) (rest M C D) xs ≤ dist H (truth M) xs := by
  have bill := exactBill M C D (fun x c d => no x d (yes x c)) xs full
  have u := total M (outside D) allItems xs
  rw [show pool (outside D) allItems xs = allItems by
    funext x; simp [pool,seen,allItems,full]] at u
  have v := greedy_rank M C xs
  rw [show seen C xs = C by funext x; simp [seen,full]] at v
  have cnt (ys : List α) :
      tally (takeItem M C) ys ≤ sizeOfMask C ys ∧
      dist (fun x => H x ∧ allowed C D x) (rest M C D) ys + wrong M C D ys ≤
        dist H (truth M) ys + spill M C D ys := by
    induction ys with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons x t ih =>
      have := yes x
      have := no x
      have live (p : rest M C D x t) : allowed C D x := p.1
      have inc (p : takeItem M C x t) : C x := p.1
      simp only [dist,wrong,spill,allowed,sizeOfMask,tally] at ih live ⊢
      grind
  have := cnt xs
  omega
end

/-- If a majority wrongly retires an outer piece, two probes
disagree with the prefix, even if the same key is drawn twice. -/
theorem vote (a b c : Bool) :
    (if (a && b || b && c || a && c) then 1 else 0 : Nat) ≤
    (if a && b then 1 else 0) + (if b && c then 1 else 0) +
      (if a && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem squareSum (xs : List Nat) :
    (xs.map (fun x => x*x)).sum ≤ xs.sum*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
    omega

theorem shrink (m : Nat) (large : 4 ≤ m) :
    4*m ≤ 8*(m-2*(m/4)) ∧ 4*(m-m/4) ≥ 3*m ∧ 8*(m-m/4) ≤ 7*m := by omega

/-- The expected excess per group at width m is bounded by m
and, above 8d, by 24d - 96d²/m. Clear denominators in both cases. -/
theorem step (m t d now later : Rat) (hd : 0 ≤ d) (big : 8*d < m)
    (lo : 3*m ≤ 4*t) (hi : 8*t ≤ 7*m)
    (recBound : t*later + 96*d*d ≤ 24*d*t ∨ (t ≤ 8*d ∧ later ≤ t))
    (risk : m*now ≤ m*later + 12*d*d) :
    m*now + 96*d*d ≤ 24*d*m := by
  have dd := Rat.mul_nonneg hd hd
  have tt : 0 < t := by grind
  have child : t*later + 96*d*d ≤ 24*d*t := by
    rcases recBound with h | ⟨h,l⟩
    · exact h
    have := Rat.mul_le_mul_of_nonneg_left (show later ≤ 8*d by grind) (Rat.le_of_lt tt)
    have := Rat.mul_le_mul_of_nonneg_left (show 6*d ≤ t by grind) hd
    grind
  have a := Rat.mul_le_mul_of_nonneg_left child (show 0 ≤ m by grind)
  have b := Rat.mul_le_mul_of_nonneg_left risk (Rat.le_of_lt tt)
  have c := Rat.mul_le_mul_of_nonneg_right hi dd
  apply Classical.byContradiction
  intro neg
  have bad : 24*d*m < m*now + 96*d*d := by grind
  have := Rat.mul_lt_mul_of_pos_left bad tt
  have := Rat.mul_nonneg (Rat.le_of_lt tt) dd
  grind

end LinearMatroid.GroupCuts

namespace LinearMatroid.GroupCuts

/-- A certified rejection rule on X stays sound on any smaller pool. -/
theorem inward {α : Type} (M Q : Rank α) (X A : Mask α) (sub : Sub A X)
    (safe : ∀ x t, X x → takeItem M allItems x t → takeItem Q X x t)
    (x : α) (t : List α) (a : A x) (win : takeItem M allItems x t) :
    takeItem Q A x t :=
  restrict_take sub a (safe x t (sub x a) win)

/-- All sizes are means. Rounding X down loses at most one
ten-thousandth of its expected volume. -/
theorem rounded (x small k gain : Rat) (pos : 0 ≤ x)
    (size : 9999*x ≤ 10000*small)
    (rank : k ≤ 2731/10000*x)
    (matched : 187/100*(273/1000*small-k)+small/4000 ≤ gain) :
    x/100000 ≤ gain := by grind

theorem maskBill (r x k missed extra : Nat)
    (rank : missed ≤ k) (balance : extra+x = r+missed) :
    missed+extra+x ≤ r+2*k := by omega

end LinearMatroid.GroupCuts
