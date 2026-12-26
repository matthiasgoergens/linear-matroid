import Std

/-! An improvement path crossing a feasible boundary cannot start
at the optimum of the intermediate relaxation. -/
namespace LinearMatroid.SlotPivot
variable {B : Type}

/-- R is the type of relaxed solutions (here B). The true predicate
is F, and D restores only the pivot block. The natural-valued score
can be the index in the strict lexicographic order on occupied sets. -/
theorem correct (q score : B → Nat) (F D : B → Prop) (lo hi : Nat)
    (best x : B) (inside : lo < q best ∧ q best < hi)
    (step : ∀ u, u ≠ best → ∃ v, score v < score u ∧
      q u ≤ q v + 1 ∧ q v ≤ q u + 1)
    (boundary : ∀ u, q u = lo ∨ q u = hi → F u)
    (relax : ∀ u, F u → D u)
    (restore : ∀ u, lo < q u → q u < hi → D u → F u)
    (ok : D x) (opt : ∀ u, D u → score x ≤ score u) : F x := by
  have reach (k : Nat) (u : B) (cost : score u ≤ k)
      (out : q u ≤ lo ∨ hi ≤ q u) :
      ∃ v, F v ∧ score v ≤ score u := by
    induction k generalizing u with
    | zero =>
      have ne : u ≠ best := by intro eq; subst u; omega
      obtain ⟨v,h,_⟩ := step u ne
      omega
    | succ k ih =>
      by_cases edge : q u = lo ∨ q u = hi
      · exact ⟨u,boundary u edge,Nat.le_refl _⟩
      have ne : u ≠ best := by intro eq; subst u; omega
      obtain ⟨v,h,a,b⟩ := step u ne
      obtain ⟨w,f,c⟩ := ih v (by omega) (by omega)
      exact ⟨w,f,by omega⟩
  by_cases edge : q x = lo ∨ q x = hi
  · exact boundary x edge
  by_cases mid : lo < q x ∧ q x < hi
  · exact restore x mid.1 mid.2 ok
  have ne : x ≠ best := by intro eq; subst x; omega
  obtain ⟨v,h,a,b⟩ := step x ne
  obtain ⟨w,f,c⟩ := reach (score v) v (Nat.le_refl _) (by omega)
  have := opt w (relax w f)
  omega
end LinearMatroid.SlotPivot
