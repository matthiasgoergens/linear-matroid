import LinearMatroid.Noisy

/-! Interleave predictions with changes to a hidden contraction set. -/
namespace LinearMatroid.WitnessRuns
open Classical LocalOrder Freeze Noisy
noncomputable section
variable {α : Type}

def price (M : Rank α) (C D A : Mask α) (xs : List α) :=
  M.r C + M.r (pool D A xs) - (M.r D + M.r (pool C A xs))

theorem release (M : Rank α) (C D A R : Mask α) (xs : List α) (sub : Sub D C) :
    mistakes R (pick M C A) xs ≤ price M C D A xs + mistakes R (pick M D A) xs := by
  have cmp (ys : List α) :
      mistakes R (pick M C A) ys + tally (pick M C A) ys ≤
      mistakes R (pick M D A) ys + tally (pick M D A) ys := by
    induction ys with
    | nil => simp [mistakes,tally]
    | cons y ys ih =>
      have le (h : pick M C A y ys) : pick M D A y ys :=
        ⟨h.1, Rank.smaller (fun _ p => p.imp_left (sub _)) h.2⟩
      simp only [mistakes,tally] at ih ⊢
      grind
  have := cmp xs
  have a := total M C A xs
  have b := total M D A xs
  unfold price
  omega

theorem unit (M : Rank α) (D A : Mask α) (x : α) (xs : List α) :
    price M (add x D) D A xs ≤ 1 := by
  unfold price
  rw [show pool (add x D) A xs = add x (pool D A xs) by
    funext y; simp [pool,add,or_assoc]]
  have := M.step x D
  have := M.step x (pool D A xs)
  omega

/-- C includes permanent contractions and temporarily contracted
exceptions. A contains only free, nonexceptional labels. -/
inductive Trace (M : Rank α) (xs : List α) :
    Mask α → Mask α → Mask α → Nat → Prop
  | stop {C A} : Trace M xs C A (fun _ => False) 0
  | hide {C D A R n} (sub : Sub C D) (next : Trace M xs D A R n) :
      Trace M xs C A R n
  | unhide {C D A R n} (sub : Sub D C) (next : Trace M xs D A R n) :
      Trace M xs C A R (price M C D A xs + n)
  | win {C A W R n} (ok : mistakes W (pick M C A) xs = 0)
      (next : Trace M xs (join C W) (fun y => A y ∧ ¬ W y) R n) :
      Trace M xs C A (join W R) n
  | lose {C A W R n} (ok : mistakes W (fun x t => ¬ pick M C A x t) xs = 0)
      (next : Trace M xs C (fun y => A y ∧ ¬ W y) R n) :
      Trace M xs C A R n

theorem errors {M : Rank α} {C A R : Mask α} {xs : List α} {n : Nat}
    (tr : Trace M xs C A R n) : mistakes R (pick M C A) xs ≤ n := by
  induction tr with
  | stop =>
    unfold mistakes
    induction xs <;> simp_all [tally]
  | @hide C D A R n sub next ih =>
    suffices mistakes R (pick M C A) xs ≤ mistakes R (pick M D A) xs by omega
    clear ih next
    induction xs with
    | nil => simp [mistakes,tally]
    | cons y ys ih =>
      have le (h : pick M D A y ys) : pick M C A y ys :=
        ⟨h.1, Rank.smaller (fun _ p => p.imp_left (sub _)) h.2⟩
      simp only [mistakes,tally] at ih ⊢
      grind
  | unhide sub next ih =>
    exact Nat.le_trans (release _ _ _ _ _ _ sub) (Nat.add_le_add_left ih _)
  | win ok next ih =>
    exact Nat.le_trans (force _ _ _ _ _ _) (by rw [ok]; omega)
  | lose ok next ih =>
    exact Nat.le_trans (delete_cost _ _ _ _ _ _) (by rw [ok]; omega)

theorem winner (M : Rank α) (C A F : Mask α) (x : α) (t : List α)
    (live : A x) (flat : M.r F < M.r (add x F)) (avoid : Sub (pool C A t) F) :
    pick M C A x t := ⟨live,Rank.smaller avoid flat⟩

theorem loser (M : Rank α) (C A F : Mask α) (x : α) (t : List α)
    (span : M.r (add x F) ≤ M.r F) (inside : Sub F (pool C A t)) :
    ¬ pick M C A x t := by
  intro h
  have := Rank.smaller inside h.2
  omega

end
end LinearMatroid.WitnessRuns
