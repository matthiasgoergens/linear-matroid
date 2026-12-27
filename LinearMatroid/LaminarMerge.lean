import LinearMatroid.NestedScan
import LinearMatroid.LaminarScreen

/-! A relaxation N supplies cheaper spanning sets C y for rejects.
The merge cost depends on partial intersections with a source cluster. -/
namespace LinearMatroid.LaminarMerge
open Classical LocalOrder LayoutSlack NestedScan LaminarScreen
noncomputable section
variable {α : Type}

def src (A H : Mask α) : Mask α := fun x => H x ∧ A x
def frame (A H : Mask α) (C : α → Mask α) : Mask α :=
  fun y => H y ∨ (¬ A y ∧ ¬ Sub (src A H) (C y))

variable (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem absorbed (U V : Mask α)
    (span : ∀ x, V x → ¬ U x → N.r (add x U) = N.r U) :
    N.r V ≤ N.r U := by
  have z (ys : List α) : tally (pick N U V) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have no : ¬pick N U V x t := by
        intro p
        have q := Rank.smaller (A := U) (fun _ h => Or.inl h) p.2
        by_cases h : U x
        · rw [show add x U = U by funext y; simp only [add]; grind] at q
          omega
        rw [span x p.1 h] at q
        omega
      simp [tally,ih,no]
  have a := total N U V xs
  have b := rankMono N xs full (U := V) (V := pool U V xs)
    (fun y v => Or.inr ⟨full y,v⟩)
  rw [z] at a
  omega

/-- The penalty p pays for exterior obstacles over exterior H labels. -/
theorem transfer (A H : Mask α) (C : α → Mask α) (p : Nat)
    (relax : ∀ X, M.r X ≤ N.r X)
    (span : ∀ y, ¬ H y → ∀ U, Sub (C y) U → N.r (add y U) = N.r U)
    (before : ∀ x t, (∃ a, xs = a ++ x::t) → ∀ y, y ∈ t → ¬ H y → ¬ C y x)
    (closed : ∀ y, A y → ¬ H y → Sub (C y) (src A H))
    (indep : N.r (src A H) + N.r (extH A H) = sizeOfMask H xs)
    (budget : N.r (extH A (frame A H C)) ≤ N.r (extH A H) + p) :
    M.r A + M.r H ≤ inside M xs botM A topM + sizeOfMask H xs + p := by
  have left := absorbed N xs full (src A H) A (by
    intro y a n
    have b : ¬ H y := fun h => n ⟨h,a⟩
    exact span y b _ (closed y a b))
  let F := frame A H C
  have rect := rectangle M xs full A F (by
    intro x t e fx ax y m u
    rcases u with f|n
    · exact f
    by_cases h : H y
    · exact .inl h
    have hx : H x := fx.elim id (fun z => False.elim (z.1 ax))
    exact .inr ⟨n,fun sub => before x t e y m h (sub x ⟨hx,ax⟩)⟩)
  have h := rankMono M xs full (U := H) (V := F) (fun _ b => .inl b)
  have d := rankMono M xs full (U := region A F) (V := topM) (fun _ _ => trivial)
  have l := relax A
  have r := relax (extH A F)
  change N.r (extH A F) ≤ _ at budget
  omega

theorem noPenalty (A H : Mask α) (C : α → Mask α)
    (span : ∀ y, ¬ H y → ∀ U, Sub (C y) U → N.r (add y U) = N.r U)
    (branches : ∀ y, ¬ A y → ¬ H y → ¬ Sub (src A H) (C y) → Sub (C y) (extH A H)) :
    N.r (extH A (frame A H C)) ≤ N.r (extH A H) := by
  apply absorbed N xs full
  rintro y ⟨f,a⟩ n
  have b : ¬ H y := fun h => n ⟨h,a⟩
  exact span y b _ (branches y a b (f.resolve_left b).2)

end
end LinearMatroid.LaminarMerge
