import LinearMatroid.PacketCrossing

/-! A promoted label can use a different canonical dot at every height. -/
namespace LinearMatroid.PacketLocal
open PacketCrossing InversionMatch
variable {α : Type} {p q : Order α} {y : α}

/-- As the restrictions grow the drop row may move earlier. -/
theorem rowMono {M N : Rank α} {x z : α}
    (inc : ∀ j, live N q p y j → live M q p y j)
    (a : dot M p q x y) (b : dot N p q z y) :
    p.pos z ≤ p.pos x := by
  apply Nat.le_of_not_gt
  intro h
  exact (transpose a).2 (inc _ (earlier (by omega) (transpose b).1))

/-- Each stage uses its own rank oracle. No assumption that the same
    outside row remains a witness on the way to the root. -/
theorem crossing (T : Pass p q) (N : Nat → Rank α)
    (inc : ∀ i, i < T.stages → ∀ j, live (N (i+1)) q p y j → live (N i) q p y j)
    (lose : ∀ i, i ≤ T.stages → ¬win (N i) p y)
    (gain : ∀ i, i ≤ T.stages → win (N i) q y) :
    ∃ i x, dot (N i) p q x y ∧ T.hit i x y ∧ T.node i x ≠ T.node i y := by
  have step (j : Nat) (hj : j ≤ T.stages) (z : α) (dz : dot (N j) p q z y)
      (below : T.key j y ≤ p.pos z) :
      ∃ i x, dot (N i) p q x y ∧ T.hit i x y ∧ T.node i x ≠ T.node i y := by
    induction j generalizing z with
    | zero =>
      rw [T.start] at below
      have ne : y ≠ z := fun eq => lose 0 hj (eq.symm ▸ source dz)
      exact False.elim (Nat.not_lt_of_ge below (direction (transpose dz) ne))
    | succ i ih =>
      have hi : i < T.stages := hj
      obtain ⟨x, d⟩ := existsDot (gain i (by omega)) p
      have dx := transpose d
      have le := rowMono (inc i hi) dx dz
      by_cases k : T.key i y ≤ p.pos x
      · exact ih (by omega) x dx k
      have h : T.hit i x y := ⟨hi, Nat.le_trans below le, Nat.lt_of_not_ge k⟩
      have ne : x ≠ y := fun eq => lose i (by omega) (eq ▸ source dx)
      exact ⟨i, x, dx, h, T.exterior h (direction dx ne)⟩
  obtain ⟨z,d⟩ := existsDot (gain T.stages (Nat.le_refl _)) p
  have dz := transpose d
  have ne : z ≠ y := fun eq => lose _ (Nat.le_refl _) (eq ▸ source dz)
  exact step _ (Nat.le_refl _) z dz
    (Nat.le_trans (T.finish z y (direction dz ne)) (T.below _ _ (Nat.le_refl _)))

end LinearMatroid.PacketLocal

namespace LinearMatroid.PacketLocal
open InversionMatch
variable {α : Type} {p q : Order α} {y : α}

def keep (S A : Mask α) : Mask α := fun z => S z ∧ A z

theorem keepAdd {S : Mask α} (A : Mask α) (hy : S y) :
    keep S (add y A) = add y (keep S A) := by
  funext z
  by_cases eq : z = y
  · subst z; simp [keep,add,hy]
  · simp [keep,add,eq]

theorem eraseAdd {S : Mask α} (A : Mask α) (hy : ¬ S y) :
    keep S (add y A) = keep S A := by
  funext z
  by_cases eq : z = y
  · subst z; simp [keep,hy]
  · simp [keep,add,eq]

def restrict (M : Rank α) (S : Mask α) : Rank α where
  r A := M.r (keep S A)
  zero := by
    rw [show keep S (fun _ => False) = (fun _ => False) by funext z; simp [keep]]
    exact M.zero
  step z A := by
    by_cases h : S z
    · rw [keepAdd A h]; exact M.step _ _
    · rw [eraseAdd A h]; omega
  diminish z A B sub := by
    by_cases h : S z
    · rw [keepAdd A h, keepAdd B h]
      exact M.diminish _ _ _ (fun t ht => ⟨ht.1,sub t ht.2⟩)
    · rw [eraseAdd A h, eraseAdd B h]; omega

theorem nested {M : Rank α} {S U : Mask α} (hy : S y) (sub : Sub S U)
    (j : Nat) (w : live (restrict M U) q p y j) : live (restrict M S) q p y j := by
  simp only [live,restrict,keepAdd _ hy,keepAdd _ (sub _ hy)] at *
  exact Rank.smaller (fun z hz => ⟨sub z hz.1,hz.2⟩) w

end LinearMatroid.PacketLocal
