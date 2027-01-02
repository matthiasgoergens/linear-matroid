import LinearMatroid.SupportElimination

/-! Single-incidence pivots and the pooled degree budget. -/
namespace LinearMatroid.PooledRows
open HiddenFrame TransposeForest
variable {α : Type}

/-- S is the residual basis without b. Every earlier event can be
explained over S and its predecessors. The old exchange certificate
recovers b even after earlier pivots have been contracted. -/
theorem pivot (M : Rank α) (xs : List α) (full : ∀ y, y ∈ xs)
    (S : Mask α) (l : List α) (b x : α)
    (free : ¬ Sp M S b)
    (step : ∀ t y a, l = a ++ y::t → Sp M (context S t) y)
    (recover : Sp M (add x (context S l)) b) :
    ¬ Sp M S x ∧ ¬ Sp M (fun y => y ∈ l) x := by
  have eq : M.r (context S l) = M.r S := by
    have h := localRank M S (fun _ => False) l (by simp)
      (fun t y a e _ => step t y a e)
    simpa [show Freeze.join S (fun _ => False) = S by funext i; simp [Freeze.join]] using h
  have fresh : ¬ Sp M (context S l) b := by
    intro h
    have m := LaminarScreen.rankMono M xs full (U := add b S)
      (V := add b (context S l)) (fun _ hy => hy.imp_right Or.inl)
    unfold Sp at *
    omega
  have win : ¬ Sp M (context S l) x := fun h => fresh (substSpan recover h)
  exact ⟨fun h => win (up h (fun _ p => .inl p)),
    fun h => win (up h (fun _ p => .inr p))⟩

def excess (m n : Nat) := m - 2*n

/-- A pruned vertex consumes one occurrence on each end of its merge.
Other cells can only lose occurrences. -/
theorem prune {m n m' : Nat} (used : m' + 2 ≤ m) :
    excess m' n ≤ excess m (n+1) := by
  unfold excess
  omega

def high (ds : List Nat) := (ds.filter (fun d => d > 2)).length

theorem core (ds : List Nat) (floor : ∀ d ∈ ds, 2 ≤ d) :
    high ds ≤ excess ds.sum ds.length := by
  have bound : high ds + 2*ds.length ≤ ds.sum := by
    induction ds with
    | nil => simp [high]
    | cons d t ih =>
      have lo := floor d (by simp)
      specialize ih (fun i hi => floor i (by simp [hi]))
      simp only [high, List.filter_cons, List.length_cons, List.sum_cons] at *
      split <;> simp_all only [List.length_cons, decide_eq_true_eq] <;> omega
  unfold excess
  omega

/-- A class of size one also satisfies the bill without a floor. -/
theorem singleton (d : Nat) : high [d] ≤ excess d 1 := by
  simp only [high, List.filter_cons, List.filter_nil, excess]
  split <;> simp_all <;> omega

end LinearMatroid.PooledRows
