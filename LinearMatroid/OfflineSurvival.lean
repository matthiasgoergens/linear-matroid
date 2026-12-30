import LinearMatroid.FaceSurvival

/-! Hindsight selection from a finite list of plans. A hit means that
the draw is served by the plan and escaped the public menu. -/
namespace LinearMatroid.OfflineSurvival
open FaceSurvival

variable {α β : Type}

def total (w : β → Rat) : List β → Rat
  | [] => 0
  | b :: bs => w b + total w bs

def update (hit : β → α → Bool) (h : β → Nat) (x : α) (b : β) : Nat :=
  if hit b x then h b + 1 else h b

private theorem grow (P : Mean α) (hit : β → α → Bool) (L : Rat)
    (pos : 0 ≤ L) (rare : ∀ b, P.avg (fun x => if hit b x then L else 1) ≤ 2)
    (h : β → Nat) (bs : List β) :
    P.avg (fun x => total (fun b => L ^ update hit h x b) bs) ≤
      2 * total (fun b => L ^ h b) bs := by
  induction bs with
  | nil => simp [total,P.const]
  | cons b bs ih =>
    simp only [total,P.add]
    have e : (fun x => L ^ update hit h x b) =
        (fun x => L ^ h b * (if hit b x then L else 1)) := by
      funext x
      simp only [update]
      split <;> simp [Rat.pow_succ]
    rw [e,P.scale]
    have := Rat.mul_le_mul_of_nonneg_left (rare b) (Rat.pow_nonneg (n := h b) pos)
    grind

private theorem dominate (L : Rat) (pos : 1 ≤ L) (h : β → Nat)
    (bs : List β) (t : Nat) (win : ∃ b ∈ bs, t ≤ h b) :
    L ^ t ≤ total (fun b => L ^ h b) bs := by
  have lo : 0 ≤ L := by grind
  have nn : ∀ l : List β, 0 ≤ total (fun b => L ^ h b) l := by
    intro l
    induction l with
    | nil => simp [total]
    | cons x xs ih => exact Rat.add_nonneg (Rat.pow_nonneg lo) ih
  obtain ⟨b,mem,hb⟩ := win
  have pow : L ^ t ≤ L ^ h b := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hb
    rw [hu]
    clear hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← Nat.add_assoc,Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left pos (Rat.pow_nonneg (n := t+u) lo)
      grind
  induction bs with
  | nil => simp at mem
  | cons x xs ih =>
    have := nn xs
    have nonneg : 0 ≤ L ^ h x := Rat.pow_nonneg lo
    simp only [total]
    simp only [List.mem_cons] at mem
    grind

open Classical in
noncomputable def win (bs : List β) (t : Nat) (h : β → Nat) : Rat :=
  if ∃ b ∈ bs, t ≤ h b then 1 else 0

theorem tail (P : Mean α) (hit : β → α → Bool) (L : Rat)
    (pos : 1 ≤ L) (rare : ∀ b, P.avg (fun x => if hit b x then L else 1) ≤ 2)
    (bs : List β) (t k : Nat) (h : β → Nat) :
    L ^ t * survive P (update hit) (win bs t) k h ≤
      2 ^ k * total (fun b => L ^ h b) bs := by
  have lo : 0 ≤ L := by grind
  induction k generalizing h with
  | zero =>
    simp only [survive,win,Rat.pow_zero,Rat.one_mul]
    split
    · rw [Rat.mul_one]; exact dominate L pos h bs t (by assumption)
    rw [Rat.mul_zero]
    induction bs with
    | nil => simp [total]
    | cons x xs ih =>
      simp at ih
      exact Rat.add_nonneg (Rat.pow_nonneg lo) (ih (by grind))
  | succ k ih =>
    rw [survive,← P.scale,Rat.pow_succ,Rat.mul_assoc]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (grow P hit L lo rare h bs)
        (Rat.pow_nonneg (by decide : (0:Rat) ≤ 2)))
    rw [← P.scale]
    exact P.mono _ _ (fun x => ih (update hit h x))

end LinearMatroid.OfflineSurvival
