import LinearMatroid.Noisy

/-! Optimisation in a block after freezing a reference basis elsewhere.
The support of y is its exchangeable basis labels (or itself inside B).
A support is assumed to span y, the usual fundamental circuit property. -/
namespace LinearMatroid.ImprovingCuts
open LocalOrder Freeze Classical
noncomputable section
variable {α : Type}

/-- Closing the set of predecessors before a greedy test changes nothing. -/
theorem close (M : Rank α) (U : Mask α) (x : α) (t : List α)
    (inc : M.r U < M.r (add x U))
    (covered : ∀ y ∈ t, M.r (add y U) ≤ M.r U) :
    M.r (seen allItems t) < M.r (add x (seen allItems t)) := by
  have ranks (s : List α) (h : ∀ y ∈ s, M.r (add y U) ≤ M.r U) :
      M.r (pool U allItems s) = M.r U := by
    have zero : tally (pick M U allItems) s = 0 := by
      induction s with
      | nil => rfl
      | cons y s ih =>
        have no : ¬ pick M U allItems y s := fun a =>
          Nat.not_lt_of_ge (h y (by simp)) (Rank.smaller (fun _ z => Or.inl z) a.2)
        simp [tally,no,ih (fun z hz => h z (by simp [hz]))]
    simpa [zero] using (total M U allItems s).symm
  have mono (ys : List α) : M.r (add x U) ≤ M.r (add x (pool U allItems ys)) := by
    have h := total M (add x U) allItems ys
    rw [show pool (add x U) allItems ys = add x (pool U allItems ys) by
      funext y; simp [pool,add,or_assoc]] at h
    omega
  exact Rank.smaller (B := pool U allItems t) (fun _ a => Or.inr a)
    (by have := ranks t covered; have := mono t; omega)

/-- It is enough that no cheap external label can replace a late
insider of this block. Edges in the reverse direction are unrestricted. -/
theorem lift (M : Rank α) (B A : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (x : α) (t : List α)
    (noCross : ∀ y ∈ t, ¬ A y → ∀ b, support y b → A b → b ∈ t)
    (winner : pick M (fun b => B b ∧ ¬ A b) A x t) :
    takeItem M allItems x t := by
  refine ⟨trivial, close M _ x t winner.2 ?_⟩
  intro y hy
  by_cases a : A y
  · let U := pool (fun b => B b ∧ ¬ A b) A t
    have mem : U y := Or.inr ⟨hy,a⟩
    change M.r (add y U) ≤ M.r U
    rw [show add y U = U by funext z; simp [add]; grind]
    exact Nat.le_refl _
  · apply Nat.le_of_not_gt
    intro inc
    apply Nat.not_lt_of_ge (span y)
    refine Rank.smaller ?_ inc
    intro b hb
    by_cases u : A b
    · exact Or.inr ⟨noCross y hy a b hb u,u⟩
    exact Or.inl ⟨ins y b hb,u⟩

def diff (G H : Mask α) : Mask α := fun x => ¬ (G x ↔ H x)

/-- G is greedy, F is the lifted answer with C fixed. The temporary
answer D after deletion contains the surviving G labels and all new
free labels of F. The assumptions below derive that inclusion from
the greedy rank tests. -/
theorem fixed (M : Rank α) (G F C : Mask α) (xs : List α)
    (same : sizeOfMask G xs = sizeOfMask F xs)
    (greedy : ∀ x t, (∃ l, xs = l ++ x::t) → (G x ↔ takeItem M allItems x t))
    (forced : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ C x → F x →
      pick M (fun y => C y ∧ F y) (fun y => ¬ C y) x t)
    (rank : tally (takeItem M (fun y => ¬ C y ∨ F y)) xs ≤ sizeOfMask G xs) :
    sizeOfMask (diff G F) xs ≤ 2 * sizeOfMask (fun x => C x ∧ diff G F x) xs := by
  let D : Mask α := fun y => ¬ C y ∨ F y
  have aux (ys : List α) (tail : ∃ l, xs = l ++ ys) :
      sizeOfMask (diff G F) ys + sizeOfMask F ys + sizeOfMask G ys ≤
        2 * tally (takeItem M D) ys + 2 * sizeOfMask (fun x => C x ∧ diff G F x) ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨l,eq⟩ := tail
      have sub := ih ⟨l ++ [x],by simp [eq]⟩
      have g (h : G x) (d : D x) : takeItem M D x t :=
        restrict_take (fun _ _ => trivial) d ((greedy x t ⟨l,eq⟩).mp h)
      have f (h : F x) (c : ¬ C x) : takeItem M D x t := by
        refine ⟨Or.inl c,Rank.smaller ?_ (forced x t ⟨l,eq⟩ c h).2⟩
        intro y hy
        by_cases cy : C y
        · exact Or.inl ⟨cy,hy.2.resolve_left (by grind)⟩
        exact Or.inr ⟨hy.1,cy⟩
      have dx : D x ↔ ¬ C x ∨ F x := Iff.rfl
      unfold sizeOfMask diff at sub ⊢
      simp only [tally] at *
      grind
  have h := aux xs ⟨[],rfl⟩
  change tally (takeItem M D) xs ≤ _ at rank
  omega

/-- Each forced disagreement inside the cover changes at most one
position outside it. Shared changes inside the cover cancel. -/
theorem bridge (G H F C : Mask α) (xs : List α)
    (g : sizeOfMask (diff G F) xs ≤ 2 * sizeOfMask (fun x => C x ∧ diff G F x) xs)
    (h : sizeOfMask (diff H F) xs ≤ 2 * sizeOfMask (fun x => C x ∧ diff H F x) xs) :
    sizeOfMask (diff G H) xs ≤ 2 * sizeOfMask C xs := by
  have aux (ys : List α) :
      sizeOfMask (diff G H) ys + 2 * sizeOfMask (fun x => C x ∧ diff G F x) ys +
        2 * sizeOfMask (fun x => C x ∧ diff H F x) ys ≤
      sizeOfMask (diff G F) ys + sizeOfMask (diff H F) ys + 2 * sizeOfMask C ys := by
    unfold sizeOfMask diff
    induction ys with
    | nil => simp [tally]
    | cons x ys ih => simp only [tally]; grind
  have := aux xs
  omega

end
end LinearMatroid.ImprovingCuts
