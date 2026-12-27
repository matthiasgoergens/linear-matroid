import LinearMatroid.OccurrenceFilter

/-! One comparison per designated occurrence after recovering
a truncated jump list. Lists of jumps run from heavy to light. -/
namespace LinearMatroid.PacketThreshold
open LocalOrder Freeze
variable {α : Type}

/-- The bit of a designated occurrence is monotone as the background shrinks. -/
theorem monotone (M : Rank α) (X : Mask α) (y : α) (t : List α)
    {A B : Mask α} (sub : Sub A B) (yes : pick M B X y t) :
    pick M A X y t :=
  ⟨yes.1,Rank.smaller (fun z h => Or.imp (sub z) id h) yes.2⟩

/-- A skipped jump leaves every occurrence unchanged. -/
theorem skip (M : Rank α) (all : List α) (full : ∀ y, y ∈ all)
    (X : Mask α) (y : α) (t : List α) (atY : ∃ p, all = p ++ y::t)
    {A B : Mask α} (sub : Sub A B)
    (eq : M.r (join A X) + M.r B = M.r (join B X) + M.r A) :
    pick M B X y t ↔ pick M A X y t :=
  OccurrenceFilter.canonical M all full A B X sub eq y t atY

/-- The predicate on the number of heavy jumps reduces to one
threshold, including the constant cases. -/
theorem threshold (P : Nat → Prop) (mono : ∀ i j, i ≤ j → P i → P j)
    (m : Nat) : ∃ k ≤ m+1, ∀ i ≤ m, P i ↔ k ≤ i := by
  induction m with
  | zero =>
    by_cases h : P 0
    · exact ⟨0, by decide, fun i _ => iff_of_true (mono 0 i (Nat.zero_le i) h) (Nat.zero_le _)⟩
    refine ⟨1, by decide, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst i
    simp [h]
  | succ m ih =>
    obtain ⟨k,hk,a⟩ := ih
    by_cases h : P (m+1)
    · refine ⟨k, by omega, fun i hi => ?_⟩
      by_cases l : i ≤ m
      · exact a i l
      have : i = m+1 := by omega
      subst i
      exact iff_of_true h hk
    exact ⟨m+2, by omega, fun i hi =>
      iff_of_false (fun p => h (mono i _ hi p)) (by omega)⟩

/-- Beyond-cap queries are the only ones that require fallback. -/
theorem overflow (cost : α → Nat) (cap : Nat) (xs : List α)
    (high : ∀ x ∈ xs, cap ≤ cost x) :
    xs.length * cap ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := high x (by simp)
    have b := ih (fun y h => high y (by simp [h]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- The single price test reads the threshold in a descending list. -/
theorem probe (w : Nat → Nat) (x k h m : Nat) (pos : 0 < k) (ok : k ≤ m)
    (split : ∀ j, j < m → (x < w j ↔ j < h)) :
    x < w (k-1) ↔ k ≤ h := by
  rw [split _ (by omega)]
  omega

end LinearMatroid.PacketThreshold
