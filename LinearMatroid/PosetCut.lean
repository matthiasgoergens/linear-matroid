import LinearMatroid.AdaptiveCut

/-! The two-label test with a public partial order. Slots are numbered
after breaking ties. See notes/batches/POSET_CUT.md. -/
namespace LinearMatroid.PosetCut
open CountRepair CountCover
variable {α : Type}

/-- P already includes transitive consequences. Only one public
step after a true dependency is needed. -/
def residual (P D : α → α → Prop) (i j : α) :=
  ¬ P i j ∧ (D i j ∨ ∃ k, D i k ∧ P k j)

/-- At a strict marginal drop, the early and late tests cannot both
pass. The early prefix is the intersection of the lower prefix with
the true predecessors of y. The late prefix excludes y and its
dependency successors. -/
theorem obstruction (f : Poly α) (P D : α → α → Prop)
    (l u t : α → Nat) (x y : α) (S : Mask α)
    (pl : ∀ i j, P i j → l i < l j)
    (pu : ∀ i j, P i j → u i < u j)
    (ltime : ∀ i, l i ≤ t i) (tu : ∀ i, t i ≤ u i)
    (dt : ∀ i j, D i j → t i < t j)
    (yx : l y < l x) (overlap : l x ≤ u y) (free : ¬ P y x)
    (before : ∀ i, S i → u i < u y ∨ P i x)
    (flat : inc f y S = inc f y (fun i => l i < l x ∧ t i < t y))
    (drop : inc f x (add y S) < inc f x S)
    (maximal : inc f y (fun i => D i y) =
      inc f y (fun i => i ≠ y ∧ ¬ D y i)) :
    (∃ i, residual P D i y ∧ l y ≤ t i) ∨
    (∃ i, residual P D y i ∧ t i ≤ u y) ∨
    (residual P D y x ∧ l x ≤ u y) := by
  classical
  by_cases a : ∃ i, residual P D i y ∧ l y ≤ t i
  · exact Or.inl a
  by_cases b : ∃ i, residual P D y i ∧ t i ≤ u y
  · exact Or.inr (Or.inl b)
  by_cases c : residual P D y x
  · exact Or.inr (Or.inr ⟨c, overlap⟩)
  have sub : Sub (fun i => D i y) (fun i => l i < l x ∧ t i < t y) := by
    intro i h
    refine ⟨?_, dt i y h⟩
    by_cases p : P i y
    · exact Nat.lt_trans (pl i y p) yx
    have lt : t i < l y := Nat.lt_of_not_ge fun ge => a ⟨i, ⟨p, Or.inl h⟩, ge⟩
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (ltime i) lt) yx
  have sup : Sub (add x S) (fun i => i ≠ y ∧ ¬ D y i) := by
    intro i hi
    rcases hi with rfl | h
    · exact ⟨fun e => by subst y; omega, fun d => c ⟨free, Or.inl d⟩⟩
    rcases before i h with z | z
    · refine ⟨fun e => by subst i; omega, fun d => ?_⟩
      exact b ⟨i, ⟨fun p => by have := pu y i p; omega, Or.inl d⟩, by have := tu i; omega⟩
    · exact ⟨fun e => by subst i; contradiction, fun d => c ⟨free, Or.inr ⟨i,d,z⟩⟩⟩
  have w := IntervalWitness.witness f x y S _ _ _
    (fun h => h.1 rfl) (fun h => Nat.lt_irrefl _ h.2) sub sup flat drop
  exact False.elim ((Nat.ne_of_lt w) maximal.symm)

end LinearMatroid.PosetCut
