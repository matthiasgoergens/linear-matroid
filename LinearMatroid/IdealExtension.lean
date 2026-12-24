import LinearMatroid.Cover

/-! Extend a submodular function from a lattice of ideals to a matroid
rank by charging one for each uncovered ground label. Labels outside
the specified mask have zero marginal. -/
namespace LinearMatroid.IdealExtension
open Classical
noncomputable section
variable {α : Type}

private theorem leastCost (I : Mask α → Prop) (cost : Mask α → Nat)
    (empty : I (fun _ => False)) :
    ∃ J, I J ∧ ∀ K, I K → cost J ≤ cost K := by
  suffices h : ∀ n, (∃ J, I J ∧ cost J = n) →
      ∃ J, I J ∧ ∀ K, I K → cost J ≤ cost K from
    h _ ⟨_,empty,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨J,hJ,eq⟩
    by_cases h : ∃ K, I K ∧ cost K < n
    · obtain ⟨K,hK,lt⟩ := h
      exact ih _ lt ⟨K,hK,rfl⟩
    exact ⟨J,hJ,fun K hK => by
      rw [eq]
      exact Nat.le_of_not_lt (fun lt => h ⟨K,hK,lt⟩)⟩

private def extra (xs : List α) (B A J : Mask α) :=
  sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs

private theorem noExtra (xs : List α) (B A : Mask α) : extra xs B A A = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [extra, sizeOfMask, tally] at *
    grind

private theorem extraStep (xs : List α) (nd : xs.Nodup) (B A J : Mask α) (x : α) :
    extra xs B A J ≤ extra xs B (add x A) J ∧
    extra xs B (add x A) J ≤ extra xs B A J + 1 ∧
    (x ∉ xs → extra xs B (add x A) J = extra xs B A J) := by
  induction xs with
  | nil => simp [extra,sizeOfMask,tally]
  | cons y ys ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    specialize ih nodup
    simp only [extra,sizeOfMask,tally,add,List.mem_cons] at *
    by_cases eq : y = x
    · subst y
      grind
    simp only [eq,false_or]
    grind

/-- Compare the two minimizing ideals with their union and intersection.
At x itself the larger query includes x unconditionally. Elsewhere we
use inclusion of the two queries. -/
private theorem extraDR (xs : List α) (B A C J K : Mask α) (x : α) (sub : Sub A C) :
    extra xs B (add x C) (fun y => J y ∨ K y) +
      extra xs B A (fun y => J y ∧ K y) ≤
    extra xs B (add x A) J + extra xs B C K := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h := sub y
    simp only [extra,sizeOfMask,tally,add] at *
    grind

/-- The extension agrees with f at every ideal and ignores labels outside B.
The last two conclusions state the upper bound by every ideal and attainment. -/
theorem extend (I : Mask α → Prop) (f : Mask α → Nat) (xs : List α) (B : Mask α)
    (nd : xs.Nodup) (empty : I (fun _ => False))
    (union : ∀ A J, I A → I J → I (fun y => A y ∨ J y))
    (inter : ∀ A J, I A → I J → I (fun y => A y ∧ J y))
    (zero : f (fun _ => False) = 0)
    (submod : ∀ A J, I A → I J →
      f (fun y => A y ∨ J y) + f (fun y => A y ∧ J y) ≤ f A + f J)
    (lip : ∀ A J, I A → I J →
      f A ≤ f J + sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs) :
    ∃ M : Rank α, (∀ A, I A → M.r A = f A) ∧
      (∀ A, M.r A = M.r (fun y => A y ∧ B y)) ∧
      (∀ A J, I J → M.r A ≤ f J + sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs) ∧
      (∀ A, ∃ J, I J ∧ M.r A = f J + sizeOfMask (fun y => A y ∧ B y ∧ ¬ J y) xs) := by
  let cost (A J : Mask α) := f J + extra xs B A J
  let best (A : Mask α) := Classical.choose (leastCost I (cost A) empty)
  let r (A : Mask α) := cost A (best A)
  have optimum (A : Mask α) : I (best A) ∧ ∀ J, I J → r A ≤ cost A J :=
    Classical.choose_spec (leastCost I (cost A) empty)
  have atIdeal (A : Mask α) (h : I A) : r A = f A := by
    have u := (optimum A).2 A h
    simp only [cost,noExtra,Nat.add_zero] at u
    exact Nat.le_antisymm u (lip A _ h (optimum A).1)
  have support (A : Mask α) : r A = r (fun y => A y ∧ B y) := by
    let D : Mask α := fun y => A y ∧ B y
    have eq (J : Mask α) : cost A J = cost D J := by
      have masks : (fun y => A y ∧ B y ∧ ¬ J y) = (fun y => D y ∧ B y ∧ ¬ J y) := by
        funext y; simp [D,and_assoc]
      unfold cost extra
      rw [masks]
    apply Nat.le_antisymm
    · exact Nat.le_trans ((optimum A).2 _ (optimum D).1) (Nat.le_of_eq (eq _))
    · exact Nat.le_trans ((optimum D).2 _ (optimum A).1) (Nat.le_of_eq (eq _).symm)
  have step (x : α) (A : Mask α) :
      r A ≤ r (add x A) ∧ r (add x A) ≤ r A + 1 := by
    have a := (optimum A).2 _ (optimum (add x A)).1
    have b := (optimum (add x A)).2 _ (optimum A).1
    have c := extraStep xs nd B A (best A) x
    have d := extraStep xs nd B A (best (add x A)) x
    unfold r cost at a b ⊢
    omega
  have diminish (x : α) (A C : Mask α) (sub : Sub A C) :
      r (add x C) + r A ≤ r (add x A) + r C := by
    have h := (optimum (add x A)).1
    have k := (optimum C).1
    have a := (optimum (add x C)).2 _ (union _ _ h k)
    have b := (optimum A).2 _ (inter _ _ h k)
    have c := submod _ _ h k
    have d := extraDR xs B A C (best (add x A)) (best C) x sub
    unfold r cost at a b ⊢
    omega
  exact ⟨⟨r, (atIdeal _ empty).trans zero, step, diminish⟩, atIdeal, support,
    fun A => (optimum A).2, fun A => ⟨best A,(optimum A).1,rfl⟩⟩

end
end LinearMatroid.IdealExtension
