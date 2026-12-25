import LinearMatroid.ExchangeCuts

namespace LinearMatroid.Runnable.ExchangeCuts

private theorem sublevel (w : Nat → Nat) (k : Nat) (L : List Nat)
    (sorted : L.Pairwise (fun x y => w x ≤ w y)) :
    ∃ rest, L = L.filter (fun x => decide (w x ≤ k)) ++ rest := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x L ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases hx : w x ≤ k
    · obtain ⟨rest, hr⟩ := ih tail
      exact ⟨rest, by simpa [List.filter_cons, hx] using hr⟩
    · have empty : L.filter (fun z => decide (w z ≤ k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp
        have := head a ha
        omega
      exact ⟨x :: L, by simp [hx, empty]⟩

/-- Greedy on a sorted ground list yields a basis in which every
exchange goes from smaller to larger or equal weight. Ties and repeated
ground labels are allowed. -/
theorem orderedBasis {r : List Nat → Nat} (law : Lawful r) (E : List Nat) (w : Nat → Nat) :
    ∃ B, Basis r [] E B ∧ ∀ x y, Exchange r [] E B x y → w x ≤ w y := by
  let le := fun x y => decide (w x ≤ w y)
  let L := E.mergeSort le
  have sorted : L.Pairwise (fun x y => w x ≤ w y) := by
    have trans : ∀ a b c, le a b = true → le b c = true → le a c = true :=
      by simp [le]; intros; omega
    have total : ∀ a b, (le a b || le b a) = true := by simp [le]; intros; omega
    simpa [le, L] using List.pairwise_mergeSort trans total E
  let B := greedy r [] [] L
  have base : Basis r [] E B := by
    obtain ⟨sub, nd, ind, span⟩ := greedyBasis law [] L
    refine ⟨fun _ h => List.mem_mergeSort.mp (sub h), nd, ind,
      span.trans (law.ext _ _ ?_)⟩
    simp [L]
  refine ⟨B, base, ?_⟩
  intro x y swap
  let p := fun z => decide (w z ≤ w y)
  obtain ⟨rest, hr⟩ := sublevel w (w y) L sorted
  let D := greedy r [] [] (L.filter p)
  have small : Basis r [] (L.filter p) D := greedyBasis law _ _
  have sub : D ⊆ B := by
    have e : B = greedy r [] D rest := by
      unfold B
      conv => lhs; rw [hr]
      simp [greedy, D, p]
    rw [e]
    exact (greedyAux law [] D rest small.2.1 small.2.2.1).1
  have contain : D ++ [] ⊆ B.filter p ++ [] := by
    simp only [List.append_nil]
    exact fun _ h => List.mem_filter.mpr ⟨sub h, (List.mem_filter.mp (small.1 h)).2⟩
  have h : r (E.filter p ++ []) = r [] + (B.filter p).length := by
    rw [← restrictInd law base p]
    apply Nat.le_antisymm
    · rw [law.ext _ (L.filter p ++ []) (by simp [L]), ← small.2.2.2]
      exact mono law contain
    · apply mono law
      simp only [List.append_nil]
      intro z hz
      obtain ⟨mem, pred⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨base.1 mem, pred⟩
  exact of_decide_eq_true ((tight law base p).mp h x y swap (by simp [p]))

end LinearMatroid.Runnable.ExchangeCuts
