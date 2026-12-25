import LinearMatroid.LaminarScreen

/-! Each missing member of an independent core can pay once per tight
ancestor. The row accounting needs no laminarity. -/
namespace LinearMatroid.QuotaCharge
open Classical Freeze LaminarScreen
variable {α : Type}

theorem localBound (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A B I J : Mask α) (core : Sub I B)
    (ind : ∀ U, Sub U I → M.r U = sizeOfMask U xs)
    (tight : M.r A = sizeOfMask (fun x => A x ∧ B x) xs)
    (inside : Sub J A)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → J x → takeItem M allItems x t)
    (early : ∀ x t, (∃ a, xs = a ++ x::t) → J x → ∀ y, A y ∧ B y → y ∈ t) :
    sizeOfMask J xs ≤ sizeOfMask (fun x => A x ∧ B x ∧ ¬I x) xs := by
  let C := fun x => A x ∧ B x
  let U := fun x => A x ∧ I x
  have g := increment M xs full C J J (fun _ h => h) wins early
  have lo := rankMono M xs full (U := U) (V := join C (fun y => J y ∧ ¬J y))
    (fun x h => .inl ⟨h.1,core x h.2⟩)
  have hi := rankMono M xs full (U := join C J) (V := A)
    (fun x h => h.elim And.left (inside x))
  rw [ind _ (fun _ h => h.2)] at lo
  have cnt (ys : List α) :
      sizeOfMask C ys ≤ sizeOfMask U ys + sizeOfMask (fun x => A x ∧ B x ∧ ¬I x) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      simp only [sizeOfMask,tally,C,U] at ih ⊢
      grind
  specialize cnt xs
  unfold C at cnt
  omega

noncomputable def count (P : α → Prop) (x : α) : Nat := @ite Nat (P x) (propDecidable _) 1 0

theorem transpose (rows : List (Mask α)) (xs : List α) :
    (rows.map fun P => sizeOfMask P xs).sum =
    (xs.map fun x => (rows.map fun P => count P x).sum).sum := by
  induction xs with
  | nil => simp [sizeOfMask,tally,List.map_const',List.sum_replicate_nat]
  | cons x t ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction rows with
    | nil => simp
    | cons p r h =>
      simp only [List.map_cons,List.sum_cons,sizeOfMask,tally,count] at h ⊢
      omega

theorem budget (rows : List (Mask α)) (xs : List α) (D : Mask α) (h : Nat)
    (cost : ∀ x, (rows.map fun P => count P x).sum ≤ h * count D x) :
    (rows.map fun P => sizeOfMask P xs).sum ≤ h * sizeOfMask D xs := by
  rw [transpose]
  induction xs with
  | nil => simp
  | cons x t ih =>
    have z := cost x
    simp only [List.map_cons,List.sum_cons,sizeOfMask,tally,Nat.mul_add,count] at ih z ⊢
    omega
end LinearMatroid.QuotaCharge
