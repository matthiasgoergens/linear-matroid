import LinearMatroid.LastLabel

/-! Trimming one side of a split. Even a wrong guess can hide
at most the rank drop on that side. -/
namespace LinearMatroid.TrimSplit
open Classical LocalOrder LastLabel
noncomputable section
variable {α : Type}

def win (M : Rank α) (A : Mask α) := pick M (fun _ => False) A

def outs (M : Rank α) (A X : Mask α) (x : α) (t : List α) :=
  ¬X x ∧ win M A x t

def score (M : Rank α) (A X : Mask α) (xs : List α) :=
  M.r X - tally (inside M (fun _ => False) A X) xs

theorem persist (M : Rank α) (A B : Mask α) (ba : Sub B A) (x : α) (t : List α)
    (b : B x) (h : win M A x t) : win M B x t :=
  ⟨b, Rank.smaller (fun y p => Or.imp_right (fun q => ⟨q.1,ba y q.2⟩) p) h.2⟩

private theorem parts (M : Rank α) (A X : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    tally (inside M (fun _ => False) A X) xs + tally (outs M A X) xs = M.r A := by
  have e := total M (fun _ => False) A xs
  rw [M.zero,Nat.zero_add,show pool (fun _ => False) A xs = A by
    funext x; simp [pool,seen,full]] at e
  rw [← e]
  clear full e
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [inside,outs,win,tally] at *
    grind

private theorem leTally (P Q : α → List α → Prop) (xs : List α)
    (h : ∀ x t, x::t <:+ xs → P x t → Q x t) : tally P xs ≤ tally Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have a := ih (fun y s g => h y s (g.trans (List.suffix_cons x t)))
    have b := h x t (List.suffix_refl _)
    simp only [tally]; grind

theorem safe (M : Rank α) (A B X T : Mask α) (ba : Sub B A)
    (keep : ∀ x, A x → ¬ X x → B x ∧ ¬ T x) (xs : List α)
    (full : ∀ x, x ∈ xs) (k : Nat) (budget : M.r X ≤ M.r T + k) :
    score M A X xs ≤ score M B T xs + k := by
  have outside := leTally (outs M A X) (outs M B T) xs (by
    intro x t _ h
    have p := keep x h.2.1 h.1
    exact ⟨p.2,persist M A B ba x t p.1 h.2⟩)
  have rank : M.r B ≤ M.r A := by
    have e := total M B A xs
    rw [show pool B A xs = A by funext x; simp [pool,seen,full]; exact ba x] at e
    omega
  have := parts M A X xs full
  have := parts M B T xs full
  unfold score
  omega

theorem tight (M : Rank α) (A B X T : Mask α) (ba : Sub B A) (xs : List α)
    (kept : ∀ x t, x::t <:+ xs → X x → win M A x t → T x ∧ B x)
    (span : M.r T ≤ tally (inside M (fun _ => False) A X) xs) :
    score M B T xs = 0 := by
  have h := leTally (inside M (fun _ => False) A X) (inside M (fun _ => False) B T) xs (by
    intro x t g p
    have a := kept x t g p.1 p.2
    exact ⟨a.1,persist M A B ba x t a.2 p.2⟩)
  unfold score
  omega

end
end LinearMatroid.TrimSplit
