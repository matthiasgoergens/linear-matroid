import LinearMatroid.LocalOrder

/-! A sorted pilot and single-label probes bound simultaneous changes.
Apply the one-sided bound on occurrences, then in the reversed dual. -/
namespace LinearMatroid.ReleaseMenu
open Classical LocalOrder
variable {α : Type}

/-- R are frozen winning copies, S pilot copies and X frozen losers.
Group x contains all copies released in the single test at x. -/
theorem losses (M : Rank α) (R S X : Mask α) (group : α → Mask α)
    (sub : ∀ x, Sub (group x) (fun i => R i ∨ S i ∨ X i))
    (self : ∀ x, group x x) (xs : List α)
    (capacity : M.r (pool R S xs) = M.r (pool R (fun i => S i ∨ X i) xs)) :
    tally (fun x t => pick M R S x t ∧
      ¬ takeItem M (fun i => R i ∨ S i ∨ X i) x t) xs ≤
    tally (fun x t => X x ∧ pick M (fun i => R i ∧ ¬ group x i)
      (fun i => S i ∨ group x i) x t) xs := by
  let V := fun i => S i ∨ X i
  let U := fun i => R i ∨ V i
  let test := fun x => pick M (fun i => R i ∧ ¬ group x i) (fun i => S i ∨ group x i) x
  have aux (ys : List α) :
      tally (fun x t => pick M R S x t ∧ ¬ takeItem M U x t) ys +
      tally (pick M R V) ys ≤
      tally (fun x t => X x ∧ test x t) ys + tally (pick M R S) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have old (h : pick M R V x t) (s : S x) :
          pick M R S x t ∧ takeItem M U x t := by
        refine ⟨⟨s,Rank.smaller ?_ h.2⟩,Or.inr (Or.inl s),Rank.smaller ?_ h.2⟩
        · rintro y (r|⟨m,a⟩)
          · exact Or.inl r
          · exact Or.inr ⟨m,Or.inl a⟩
        · rintro y ⟨m,r|v⟩
          · exact Or.inl r
          · exact Or.inr ⟨m,v⟩
      have new (h : pick M R V x t) (a : ¬ S x) : X x ∧ test x t := by
        refine ⟨h.1.resolve_left a,Or.inr (self x),Rank.smaller ?_ h.2⟩
        rintro y (r|⟨m,s|g⟩)
        · exact Or.inl r.1
        · exact Or.inr ⟨m,Or.inl s⟩
        · rcases sub x y g with r|v
          · exact Or.inl r
          · exact Or.inr ⟨m,v⟩
      have mem : pick M R S x t → S x := fun h => h.1
      simp only [tally]
      grind
  have p := total M R S xs
  have q := total M R V xs
  change M.r (pool R S xs) = M.r (pool R V xs) at capacity
  have eq : tally (pick M R S) xs = tally (pick M R V) xs := by omega
  specialize aux xs
  rw [eq] at aux
  exact Nat.le_of_add_le_add_right aux

/-- Movement on the pilot is bounded by its initial movement
plus the two directions of the singleton tests. -/
theorem triangle (z early late : Nat) :
    (late-z)+(z-late) ≤ (early-z)+(z-early)+(early-late)+(late-early) := by omega

end LinearMatroid.ReleaseMenu
