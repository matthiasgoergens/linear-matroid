import LinearMatroid.ReceiptCut

/-! A dependent mask is allowed. Target groups may overlap on prerequisites.
The rank excess is charged against the number of prerequisites, not their rank. -/
namespace LinearMatroid.ReceiptCut
open Classical LocalOrder Repair Freeze LaminarScreen
noncomputable section
variable {α ι : Type}

theorem dependentCharge (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B A C : Mask α) (ba : Sub B A) (cb : Sub C B)
    (e f : Nat) (defect : sizeOfMask B xs ≤ M.r B + f)
    (excess : M.r (fun x => C x ∨ (A x ∧ ¬B x)) ≤ sizeOfMask C xs + e) :
    tally (fun x t => ¬B x ∧ takeItem M A x t) xs +
      2 * tally (fun x t => B x ∧ ¬takeItem M A x t ∧ ¬C x) xs ≤
    tally (fun x t => B x ∧ ¬takeItem M A x t) xs + (2*e + f) := by
  let U : Mask α := fun x => C x ∨ (A x ∧ ¬B x)
  let L := fun x t => B x ∧ ¬takeItem M A x t ∧ ¬C x
  have h (ys : List α) :
      tally L ys + tally (pick M U B) ys + sizeOfMask C ys ≤ sizeOfMask B ys := by
    induction ys with
    | nil => simp [tally,sizeOfMask]
    | cons x t ih =>
      have w (p : pick M U B x t) : takeItem M A x t ∧ ¬C x := by
        refine ⟨⟨ba x p.1, Rank.smaller ?_ p.2⟩,?_⟩
        · rintro y ⟨m,a⟩
          by_cases b : B y
          · exact .inr ⟨m,b⟩
          exact .inl (.inr ⟨a,b⟩)
        intro c
        have e : add x (pool U B t) = pool U B t := by
          funext z; exact propext ⟨fun g => g.elim (fun eq => eq ▸ (show pool U B t x from .inl (.inl c))) id,Or.inr⟩
        have := p.2; rw [e] at this; omega
      have b : pick M U B x t → B x := And.left
      have u := cb x
      simp only [sizeOfMask,tally] at ih ⊢
      unfold L at *
      grind
  have eq : pool U B xs = A := by
    funext x; simp [pool,seen,U,full]; grind [Sub]
  have z := total M U B xs
  rw [eq] at z
  have := rankMono M xs full ba
  specialize h xs
  have h2 (ys : List α) :
      tally (fun x t => B x ∧ ¬takeItem M A x t) ys + tally (takeItem M A) ys =
      tally (fun x t => ¬ B x ∧ takeItem M A x t) ys + sizeOfMask B ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [sizeOfMask,tally] at *
      grind
  specialize h2 xs
  rw [greedy_rank] at h2
  rw [show seen A xs = A by funext x; simp [seen,full]] at h2
  change M.r U ≤ _ at excess
  unfold L at h
  omega

theorem dependentCut (M : Rank α) (B : Mask α) (G : α → ι) (J : α → List ι)
    (xs : List α) (full : ∀ x, x ∈ xs) (is : List ι) (nd : is.Nodup) (c : Nat)
    (sub : ∀ x, J x ⊆ is) (deg : ∀ x, 2 * (J x).length ≤ c+1)
    (late : ∀ x t, (∃ a, xs = a ++ x::t) → B x → ∀ i ∈ J x, ∀ y ∈ t, ¬B y → G y ≠ i)
    (src : ∀ s, Sub (hit J s) B) (e f : Nat) (defect : sizeOfMask B xs ≤ M.r B + f)
    (excess : ∀ s, M.r (fun x => hit J s x ∨ (keep G B s x ∧ ¬B x)) ≤
      sizeOfMask (hit J s) xs + e) :
    massD c is (fun s => tally (fun x t => ¬B x ∧ takeItem M (keep G B s) x t) xs) ≤
      massD c is (fun _ => 2*e + f) := by
  let o := fun s => tally (fun x t => lost M B G s x t ∧ ¬hit J s x) xs
  have exp := exposed M B G J xs is nd c sub deg late
  have u := mono c is
    (fun s => tally (fun x t => ¬B x ∧ takeItem M (keep G B s) x t) xs + (o s + o s))
    (fun s => tally (lost M B G s) xs + (2*e + f)) (by
      intro s
      have h := dependentCharge M xs full B (keep G B s) (hit J s)
        (fun _ b => .inl b) (src s) e f defect (excess s)
      unfold o lost
      simp only [and_assoc,Nat.two_mul] at h ⊢
      exact h)
  simp only [plus] at u ⊢
  unfold o at u
  omega

theorem retention (M : Rank α) (B : Mask α) (G : α → ι)
    (xs : List α) (is : List ι) (nd : is.Nodup) (c : Nat)
    (groups : ∀ x, ¬B x → G x ∈ is) :
    massD c is (fun _ => tally (fun x t => ¬B x ∧ takeItem M allItems x t) xs) ≤
    (c+1) * massD c is (fun s => tally (fun x t => ¬B x ∧ takeItem M (keep G B s) x t) xs) := by
  induction xs with
  | nil => exact Nat.le_mul_of_pos_left _ (by omega)
  | cons x t ih =>
    simp only [tally,plus,Nat.mul_add]
    apply Nat.add_le_add _ ih
    by_cases h : B x
    · simp only [h,not_true_eq_false,false_and,ite_false]
      exact Nat.le_mul_of_pos_left _ (by omega)
    let f := fun _ : Mask ι => @ite Nat (¬B x ∧ takeItem M allItems x t) (Classical.propDecidable _) 1 0
    have a := coin c is nd (G x) (groups x h) f (fun _ => rfl)
    refine Nat.le_trans (Nat.le_of_eq a) (Nat.mul_le_mul_left _ ?_)
    apply mono
    intro s
    have imp (w : s (G x)) : takeItem M allItems x t → takeItem M (keep G B s) x t :=
      restrict_take (fun _ _ => trivial) (.inr w)
    unfold f
    grind

theorem massConst (c : Nat) (is : List ι) (v : Nat) :
    massD c is (fun _ => v) = (c+1)^is.length * v := by
  induction is with
  | nil => simp [massD]
  | cons i t ih =>
    simp only [massD,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul,Nat.one_mul]

theorem rankError (M : Rank α) (B : Mask α) (G : α → ι) (J : α → List ι)
    (xs : List α) (full : ∀ x, x ∈ xs) (is : List ι) (nd : is.Nodup) (c : Nat)
    (sub : ∀ x, J x ⊆ is) (deg : ∀ x, 2 * (J x).length ≤ c+1)
    (late : ∀ x t, (∃ a, xs = a ++ x::t) → B x → ∀ i ∈ J x, ∀ y ∈ t, ¬B y → G y ≠ i)
    (groups : ∀ x, ¬B x → G x ∈ is)
    (src : ∀ s, Sub (hit J s) B) (e f : Nat) (defect : sizeOfMask B xs ≤ M.r B + f)
    (excess : ∀ s, M.r (fun x => hit J s x ∨ (keep G B s x ∧ ¬B x)) ≤
      sizeOfMask (hit J s) xs + e) :
    tally (fun x t => ¬B x ∧ takeItem M allItems x t) xs ≤ (c+1)*(2*e+f) := by
  have u := Nat.le_trans (retention M B G xs is nd c groups)
    (Nat.mul_le_mul_left (c+1) (dependentCut M B G J xs full is nd c sub deg late src e f defect excess))
  rw [massConst,massConst,Nat.mul_left_comm] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by omega))

end
end LinearMatroid.ReceiptCut
