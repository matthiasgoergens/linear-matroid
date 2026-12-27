import LinearMatroid.LayoutSlack

/-! A rectangle of known comparisons gives a sharp bound on a cut.
Lists run expensive first. D is H union the exterior of A. -/
namespace LinearMatroid.NestedScan
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type}
def botM : Mask α := fun _ => False
def topM : Mask α := fun _ => True
def extH (A H : Mask α) : Mask α := fun x => H x ∧ ¬ A x
def region (A H : Mask α) : Mask α := fun x => H x ∨ ¬ A x

variable (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include full

/-- If every A-item in D sees only H-items before it in D, its
aggregate contribution is at least r(H) - r(H outside A). -/
theorem lowerPart (A H D : Mask α) (hd : Sub H D)
    (clean : ∀ x t, (∃ a, xs = a ++ x::t) → H x → A x →
      ∀ y, y ∈ t → D y → H y) :
    M.r H ≤ M.r (extH A H) + inside M xs botM A D := by
  have h := balance M xs full (A := extH A H) (D := H) (fun _ p => p.1) A
  have cmp (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      inside M ys (extH A H) A H + outside M ys (extH A H) A H ≤
      inside M ys botM A D := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a ++ [x], by simp [e]⟩
      have imp (p : pick M (extH A H) H x t) : A x ∧ pick M botM D x t := by
        have ax : A x := by
          apply Classical.byContradiction; intro n
          have eq : add x (pool (extH A H) H t) = pool (extH A H) H t := by
            funext y
            exact propext ⟨fun q => q.elim (fun r => by subst y; exact Or.inl ⟨p.1,n⟩) id, Or.inr⟩
          have := p.2
          rw [eq] at this
          omega
        refine ⟨ax,hd x p.1,Rank.smaller ?_ p.2⟩
        rintro y (u|⟨m,d⟩)
        · exact False.elim u
        exact .inr ⟨m,clean x t ⟨a,e⟩ p.1 ax y m d⟩
      simp only [inside,outside,tally] at ih ⊢
      grind
  have := cmp xs ⟨[],rfl⟩
  omega

theorem splitCount (A D : Mask α) :
    inside M xs botM A D + outside M xs botM A D = M.r D := by
  have h := balance M xs full (A := botM) (D := D) (fun _ p => False.elim p) A
  rw [show M.r botM = 0 from M.zero, Nat.zero_add] at h; exact h

/-- Known comparisons S before Z, expressed by absence of cheaper Z
in each S-tail. No condition on either of the other quadrants. -/
theorem rectangle (A H : Mask α)
    (clean : ∀ x t, (∃ a, xs = a ++ x::t) → H x → A x →
      ∀ y, y ∈ t → region A H y → H y) :
    M.r topM + M.r H ≤ inside M xs botM A topM +
      M.r (extH A H) + M.r (region A H) := by
  have h := lowerPart M xs full A H (region A H) (fun _ p => .inl p) clean
  have b := splitCount M xs full A topM
  have c := splitCount M xs full A (region A H)
  have s := restrictMore M xs (D := topM) (C := region A H)
    (fun _ _ => trivial) (X := fun x => ¬ A x) (fun _ p => .inr p) botM
  change outside M xs botM A topM ≤ outside M xs botM A (region A H) at s
  omega

def Initial (xs : List α) (U : Mask α) :=
  ∀ x t, (∃ a, xs = a ++ x::t) → U x → ∀ y, y ∈ t → U y

theorem initialRank (U : Mask α) (early : Initial xs U) :
    inside M xs botM U topM = M.r U := by
  have h := lowerPart M xs full U U topM (fun _ _ => trivial)
    (fun x t e p _ y m _ => early x t e p y m)
  rw [show extH U U = botM by funext x; simp [extH,botM],
      show M.r botM = 0 from M.zero] at h
  have s := restrictMore M xs (D := topM) (C := U)
    (fun _ _ => trivial) (X := U) (fun _ p => p) botM
  have := splitCount M xs full U U
  omega

/-- Equality for the order W,S,Z,T. -/
theorem attained (A H : Mask α)
    (w : Initial xs (extH A H)) (h : Initial xs H) (d : Initial xs (region A H)) :
    M.r topM + M.r H = inside M xs botM A topM +
      M.r (extH A H) + M.r (region A H) := by
  rw [← initialRank M xs full _ w, ← initialRank M xs full _ h,
      ← initialRank M xs full _ d, ← splitCount M xs full A topM]
  suffices ∀ ys : List α, outside M ys botM A topM + inside M ys botM H topM =
      inside M ys botM (extH A H) topM + inside M ys botM (region A H) topM by
    have := this xs
    omega
  intro ys
  induction ys with
  | nil => rfl
  | cons x t ih =>
    simp only [inside,outside,tally,extH,region] at ih ⊢
    by_cases a : A x <;> by_cases b : H x <;> simp [a,b] <;> omega

/-- With a calibrated prefix, the spread between any two answers is
at most the nullity of H. The second order can even be unrestricted. -/
theorem spread (A H : Mask α)
    (clean : ∀ x t, (∃ a, xs = a ++ x::t) → H x → A x →
      ∀ y, y ∈ t → region A H y → H y)
    (cal : M.r A + M.r (extH A H) ≤ sizeOfMask H xs)
    (ys : List α) (allY : ∀ x, x ∈ ys) :
    inside M ys botM A topM + M.r H ≤
      inside M xs botM A topM + sizeOfMask H xs := by
  have a := rectangle M xs full A H clean
  have b := restrictMore M ys (C := A) (D := topM) (fun _ _ => trivial)
    (X := A) (fun _ p => p) botM
  have c := splitCount M ys allY A A
  have d := total M (region A H) topM xs
  rw [show pool (region A H) topM xs = topM by
        funext x; simp [pool,seen,full,topM]] at d
  omega

end
end LinearMatroid.NestedScan
