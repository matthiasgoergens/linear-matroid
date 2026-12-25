import LinearMatroid.ImprovingCuts
import LinearMatroid.FlatPacking

/-! Charging failed cross-block tests once per external label.
Each local problem contracts the other C blocks. -/
namespace LinearMatroid.PrefixBlocks
open Classical LocalOrder Freeze ImprovingCuts
noncomputable section
variable {α : Type}

/-- F is the contracted set, A the local domain, H the set of
untrusted external labels. A good local winner still wins after
deleting H globally, even when the local spanning sets use H. -/
theorem lift (M : Rank α) (F A H : Mask α) (x : α) (t : List α)
    (safe : ¬ H x)
    (external : ∀ y ∈ t, ¬ H y → ¬ A y →
      M.r (add y (pool F A t)) ≤ M.r (pool F A t))
    (win : pick M F A x t) : takeItem M (fun y => ¬ H y) x t := by
  let ys := t.filter (fun y => decide (¬ H y))
  have eq : seen (fun y => ¬ H y) t = seen allItems ys := by
    funext y; simp [seen,ys,allItems]
  refine ⟨safe,?_⟩
  rw [eq]
  apply close M (pool F A t) x ys win.2
  intro y hy
  obtain ⟨mem,good⟩ := List.mem_filter.mp hy
  by_cases a : A y
  · have m : pool F A t y := Or.inr ⟨mem,a⟩
    rw [show add y (pool F A t) = pool F A t by
      funext z; unfold add; grind]
    exact Nat.le_refl _
  exact external y mem (of_decide_eq_true good) a

/-- A support in the local reference basis can use the frozen
labels without any weight condition. -/
theorem cover (M : Rank α) (F A S : Mask α) (y : α) (t : List α)
    (span : M.r (add y S) ≤ M.r S)
    (ins : ∀ z, S z → ¬ F z → A z ∧ z ∈ t) :
    M.r (add y (pool F A t)) ≤ M.r (pool F A t) := by
  apply Nat.le_of_not_gt
  intro h
  apply Nat.not_lt_of_ge span
  apply Rank.smaller _ h
  intro z m
  by_cases f : F z
  · exact Or.inl f
  exact Or.inr (ins z m f).symm

/-- P is any prediction, including one made by local selections.
Only the predicted labels outside H which fail the local test cost
extra. The charge for H is independent of the number of blocks. -/
theorem errors (M : Rank α) (P H : Mask α) (F A : α → Mask α)
    (xs : List α)
    (good : ∀ x t, (∃ l, xs = l ++ x::t) → P x → ¬ H x →
      ∀ y ∈ t, ¬ H y → ¬ A x y →
        M.r (add y (pool (F x) (A x) t)) ≤ M.r (pool (F x) (A x) t)) :
    tally (fun x t => P x ∧ ¬ takeItem M allItems x t) xs ≤
      sizeOfMask H xs +
      tally (fun x t => P x ∧ ¬ H x ∧ ¬pick M (F x) (A x) x t) xs := by
  let D := fun y => ¬ H y
  have charge (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally (fun x t => P x ∧ ¬ takeItem M allItems x t) ys +
      tally (takeItem M allItems) ys ≤
      sizeOfMask H ys +
      tally (fun x t => P x ∧ ¬ H x ∧ ¬pick M (F x) (A x) x t) ys +
      tally (takeItem M D) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨l,e⟩ := tail
      specialize ih ⟨l++[x],by simp [e]⟩
      have a (p : P x) (h : ¬ H x) (w : pick M (F x) (A x) x t) :
          takeItem M D x t := lift M _ _ H x t h (good x t ⟨l,e⟩ p h) w
      have b (h : ¬ H x) (w : takeItem M allItems x t) :
          takeItem M D x t := restrict_take (fun _ _ => trivial) h w
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have h := charge xs ⟨[],rfl⟩
  have mono := total M (seen D xs) allItems xs
  rw [show pool (seen D xs) allItems xs = seen allItems xs by
    funext y; simp [pool,seen,allItems]; grind] at mono
  rw [greedy_rank, greedy_rank] at h
  omega

/-- Greedy takes exactly the projected rank of the proposed cheapest
prefix inside one block. -/
theorem selection (M : Rank α) (F A P : Mask α) (xs : List α) (sub : Sub P A)
    (early : ∀ x t, (∃ l, xs = l ++ x::t) → P x → ∀ y ∈ t, A y → P y) :
    tally (fun x t => P x ∧ ¬ pick M F A x t) xs + M.r (pool F P xs) =
      sizeOfMask P xs + M.r F := by
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally (fun x t => P x ∧ ¬ pick M F A x t) ys +
      tally (pick M F P) ys = sizeOfMask P ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      obtain ⟨l,e⟩ := tail
      specialize ih ⟨l++[x],by simp [e]⟩
      have eq : pick M F P x t ↔ P x ∧ pick M F A x t := by
        by_cases p : P x
        · have same : pool F P t = pool F A t := by
            funext y
            have a := early x t ⟨l,e⟩ p y
            have b := sub y
            unfold pool seen; grind
          simp [pick,p,same,sub x p]
        simp [pick,p]
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have := aux xs ⟨[],rfl⟩
  have := total M F P xs
  omega

/-- A feasible assignment fills every prefix when the sum of the
projected ranks is tight. -/
theorem tight (pairs : List (Nat × Nat))
    (fits : ∀ p ∈ pairs, p.1 ≤ p.2)
    (eq : (pairs.map Prod.fst).sum = (pairs.map Prod.snd).sum) :
    ∀ p ∈ pairs, p.1 = p.2 := by
  have le (l : List (Nat × Nat)) (h : ∀ p ∈ l, p.1 ≤ p.2) :
      (l.map Prod.fst).sum ≤ (l.map Prod.snd).sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.forall_mem_cons,List.map_cons,List.sum_cons] at h ⊢
      exact Nat.add_le_add h.1 (ih h.2)
  induction pairs with
  | nil => simp
  | cons a t ih =>
    simp only [List.forall_mem_cons,List.map_cons,List.sum_cons] at fits eq ⊢
    have := le t fits.2
    exact ⟨by omega, ih fits.2 (by omega)⟩

/-- Under the uniform projection promise, rank on a mixed prefix is
a sum of ordinary selection counts. -/
theorem quota (s i z capacity : Nat) (fills : i + capacity = s) :
    i + min z capacity = min (i+z) s := by omega


/-- I is an old prefix, J its assigned part, F the other incoming
blocks and X the selected incoming labels in this block. If J fills
the projected rank of I, it can replace I even after adding X. -/
theorem mixed (M : Rank α) (xs : List α) (full : ∀ y, y ∈ xs)
    (F I J X : Mask α) (ji : Sub J I)
    (s i z capacity : Nat)
    (span : M.r (join F J) = M.r F + i)
    (tightI : M.r (join F I) + capacity = M.r F + s)
    (fills : i + capacity = s)
    (uniform : M.r (join (join F I) X) = M.r (join F I) + min z capacity) :
    M.r (join (join F J) X) = M.r F + min (i+z) s := by
  have a : Sub (join F J) (join F I) := fun y => Or.imp_right (ji y)
  have up := dr M xs full a X
  have down := FlatPacking.expansion M xs full (join (join F J) X) (join (join F I) X)
  have eq : join (join (join F J) X) (join (join F I) X) = join (join F I) X := by
    funext y
    exact propext ⟨fun p => p.elim (Or.imp_left (a y)) id,Or.inr⟩
  rw [eq] at down
  have := quota s i z capacity fills
  omega

/-- When q independent old labels are contracted, one rank unit
disappears at each step, so two distinct blocks cannot go to zero
at the same time. Costs here are the sums over all other blocks. -/
theorem distinct (a b a' b' rest rest' : Nat)
    (step : a + b + rest = a' + b' + rest' + 1)
    (mono : rest' ≤ rest) (hit : 0 < a) (other : 0 < b)
    (gone : a' = 0) : 0 < b' := by omega

end
end LinearMatroid.PrefixBlocks
