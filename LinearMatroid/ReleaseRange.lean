import LinearMatroid.LayoutSlack

/-! The largest possible number of winners inside a cut, over every
release of a fixed reference basis, occurs in one cross-only solve. -/
namespace LinearMatroid.ReleaseRange
open Classical LocalOrder LayoutSlack
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α)

def count (A X D : Mask α) :=
  M.r (fun y => A y ∧ X y) + inside M xs A X D

theorem gain {A C D E X : Mask α} (ca : Sub C A) (ed : Sub E D)
    (same : ∀ y, X y → A y → C y) (stay : ∀ y, X y → D y → E y) :
    count M xs A X D ≤ count M xs C X E := by
  have eq : (fun y => A y ∧ X y) = (fun y => C y ∧ X y) := by
    funext y
    exact propext ⟨fun h => ⟨same y h.2 h.1,h.2⟩,fun h => ⟨ca y h.1,h.2⟩⟩
  unfold count
  rw [eq]
  apply Nat.add_le_add_left
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp : X x ∧ pick M A D x t → X x ∧ pick M C E x t :=
      fun h => ⟨h.1,stay x h.1 h.2.1,Rank.smaller
        (fun y u => Or.imp (ca y) (fun z => ⟨z.1,ed y z.2⟩) u) h.2.2⟩
    simp only [inside,tally] at *
    split <;> split <;> grind

theorem complement (full : ∀ x, x ∈ xs) {A D : Mask α} (ad : Sub A D)
    (X : Mask α) (ind : M.r A = M.r (fun y => A y ∧ X y) +
        M.r (fun y => A y ∧ ¬ X y)) :
    count M xs A X D + count M xs A (fun y => ¬ X y) D = M.r D := by
  have h := balance M xs full ad X
  unfold count
  unfold inside outside at *
  dsimp only
  omega

/-- A ⊆ B ⊆ D. Independence and spanning of B are used only through
rank identities for its subsets and supersets. -/
theorem maximum (full : ∀ x, x ∈ xs) {A B D : Mask α}
    (ab : Sub A B) (bd : Sub B D) (X : Mask α)
    (ind : ∀ C, Sub C B → M.r C = M.r (fun y => C y ∧ X y) +
        M.r (fun y => C y ∧ ¬ X y))
    (span : ∀ E, Sub B E → M.r E = M.r B) :
    count M xs A X D ≤ count M xs (fun y => B y ∧ X y) X (fun y => B y ∨ X y) := by
  let C : Mask α := fun y => A y ∧ X y
  let E : Mask α := fun y => D y ∧ (B y ∨ X y)
  let L : Mask α := fun y => B y ∧ X y
  let U : Mask α := fun y => B y ∨ X y
  have cb : Sub C B := fun y h => ab y h.1
  have be : Sub B E := fun y h => ⟨bd y h,.inl h⟩
  have lb : Sub L B := fun _ h => h.1
  have bu : Sub B U := fun _ h => .inl h
  have one := gain M xs (A := A) (C := C) (D := D) (E := E) (X := X)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h a => ⟨a,h⟩) (fun _ h d => ⟨d,.inr h⟩)
  have two := gain M xs (A := L) (C := C) (D := U) (E := E) (X := fun y => ¬ X y)
    (fun y h => ⟨ab y h.1,h.2⟩) (fun _ h => h.2)
    (fun _ h a => (h a.2).elim) (fun y h u => be y (u.resolve_right h))
  have r := complement M xs full (A := C) (D := E) (fun y h => be y (cb y h)) X (ind C cb)
  have s := complement M xs full (A := L) (D := U) (fun y h => bu y (lb y h)) X (ind L lb)
  rw [span E be] at r
  rw [span U bu] at s
  change _ ≤ count M xs L X U
  omega

/-- Counts on an interval are differences of prefix counts. -/
theorem interval (al ar bl br u v left right : Nat)
    (a : ar = al + u) (b : br = bl + v)
    (l : bl ≤ al + left) (r : ar ≤ br + right) :
    u ≤ v + left + right := by omega

end
end LinearMatroid.ReleaseRange

namespace LinearMatroid.ReleaseRange

/-- A geometric bound for all levels up to the last small spacing. -/
theorem early (j : Nat) : ((List.range j).map (fun i => 8^i)).sum + 1 ≤ 8^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Nat.pow_succ]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega

/-- With a common denominator cleared, charges in the tail halve. -/
inductive Tail : Nat → Nat → Prop
  | stop (x) : Tail x x
  | step {x y s} : 2*y ≤ x → Tail y s → Tail x (x+s)

theorem late {x s : Nat} (run : Tail x s) : s ≤ 2*x := by
  induction run <;> omega

/-- A gap of range r incident to a cell of size at most m can pay
at most min(m,r) units. The multiplier goes up by eight. -/
theorem halves (m n w r : Nat) (jump : 16*m ≤ n) :
    2 * ((8*w)*r) * m ≤ w*r*n := by
  have := Nat.mul_le_mul_left (w*r) jump
  grind

end LinearMatroid.ReleaseRange
