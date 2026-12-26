import LinearMatroid.Cover

/-! Couple each column of a virtual rank cover separately to a list
of experiments. A virtual row can be used once in every column. -/
namespace LinearMatroid.FilterCoupling
open Classical
noncomputable section
variable {α ι : Type}

def count (P : ι → Prop) (rows : List ι) : Nat :=
  (rows.map fun i => if P i then 1 else 0).sum

theorem couple {P : ι → Prop} {Q : Mask α → Prop} {rows : List ι}
    {targets : List (Mask α)} {f : ι → Mask α}
    (assign : ∃ extra, List.Perm (rows.map f ++ extra) targets)
    (lift : ∀ i ∈ rows, P i → Q (f i)) :
    count P rows ≤ count Q targets := by
  have localBound : count P rows ≤ count Q (rows.map f) := by
    clear assign
    induction rows with
    | nil => exact Nat.le_refl _
    | cons i rows ih =>
      have := lift i (by simp)
      have := ih (fun j h => lift j (by simp [h]))
      simp only [count,List.map_cons,List.sum_cons] at *
      grind
  apply Nat.le_trans localBound
  obtain ⟨l,perm⟩ := assign
  have eq : count Q (rows.map f ++ l) = count Q targets := by
    unfold count
    exact (perm.map (fun i => if Q i then 1 else 0)).sum_nat
  rw [← eq]
  simp [count,List.sum_append]

def total (P : ι → α → List α → Prop) (rows : List ι) (xs : List α) :=
  (rows.map fun i => tally (P i) xs).sum

theorem total_cons (P : ι → α → List α → Prop) (rows : List ι) (x : α) (xs : List α) :
    total P rows (x::xs) = count (fun i => P i x xs) rows + total P rows xs := by
  induction rows with
  | nil => simp [total,count]
  | cons i rows ih =>
    simp only [total,count,List.map_cons,List.sum_cons,tally] at *
    omega

theorem transport (M : Rank α) (rows : List ι) (targets : List (Mask α))
    (f U : α → ι → Mask α)
    (assign : ∀ x, ∃ extra, List.Perm (rows.map (f x) ++ extra) targets)
    (contains : ∀ x i, f x i x)
    (enlarge : ∀ x i, Sub (f x i) (U x i)) (xs : List α) :
    total (fun i x t => takeItem M (U x i) x t) rows xs ≤
      (targets.map fun A => M.r (seen A xs)).sum := by
  suffices h : total (fun i x t => takeItem M (U x i) x t) rows xs ≤
      total (takeItem M) targets xs by
    simpa only [total, greedy_rank] using h
  induction xs with
  | nil =>
    refine Nat.le_trans ?_ (Nat.zero_le _)
    clear assign; induction rows <;> simp_all [total,tally]
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (couple (assign x)
      (fun i _ hx => restrict_take (enlarge x i) (contains x i) hx)) ih

theorem safe (M : Rank α) (A : Mask α) (x : α) (t : List α) (inc : A x)
    (win : takeItem M allItems x t) : takeItem M A x t :=
  restrict_take (fun _ _ => trivial) inc win

/-- A shadow price bounded by the cost of every accessible virtual
row also bounds the supported test in each column of a transport. -/
theorem price (c : ι → Nat) (y : Mask α → Nat) (rows : List ι)
    (targets : List (Mask α)) (f : ι → Mask α)
    (assign : ∃ extra, List.Perm (rows.map f ++ extra) targets)
    (localPrice : ∀ i ∈ rows, c i ≤ y (f i)) :
    (rows.map c).sum ≤ (targets.map y).sum := by
  obtain ⟨l,perm⟩ := assign
  rw [← (perm.map y).sum_nat, List.map_append, List.sum_append]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  clear perm
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (localPrice i (by simp)) (ih fun j h => localPrice j (by simp [h]))

end
end LinearMatroid.FilterCoupling
