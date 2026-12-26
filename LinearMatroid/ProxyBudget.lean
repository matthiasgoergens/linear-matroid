import LinearMatroid.NestedReports

/-! A rank interval common to several reports pays once for the
whole star. See PROXY_BUDGET.md. -/
namespace LinearMatroid.ProxyBudget

/-- The endpoints and heavy reports together give at most K+2 guesses. -/
theorem guesses (mass K : Nat) (xs : List Nat) (pos : 0 < mass)
    (total : xs.sum ≤ mass) (large : ∀ x ∈ xs, mass ≤ K*x) :
    xs.length + 2 ≤ K + 2 :=
  Nat.add_le_add_right (NestedReports.heavy mass K xs pos total large) _

/-- The common range may already have been tightened by other facts.
Any successful non-guessed report moves both endpoints inwards. -/
theorem shrink (lo hi a b z K : Nat)
    (old : lo ≤ z ∧ z ≤ hi) (report : a ≤ z ∧ z ≤ b)
    (left : ¬(a ≤ lo ∧ lo ≤ b)) (right : ¬(a ≤ hi ∧ hi ≤ b))
    (light : K * (min hi b + 1 - max lo a) < hi + 1 - lo) :
    lo < a ∧ b < hi ∧ K * (b + 1 - a) < hi + 1 - lo := by
  have p : lo < a := by omega
  have q : b < hi := by omega
  rw [Nat.min_eq_right (by omega),Nat.max_eq_right (by omega)] at light
  exact ⟨p,q,light⟩

def Valid (K start : Nat) : List (Bool × Nat) → Prop
  | [] => True
  | (fresh,w)::rest =>
    0 < w ∧ w ≤ start ∧ (fresh = true → K * w ≤ start) ∧ Valid K w rest

/-- Forget the guessed steps, which can only decrease the surviving
mass. Count the large contractions at different proxies separately. -/
theorem capacity (K : Nat) (start : Nat) (steps : List (Bool × Nat))
    (ok : Valid K start steps)
    (pos : 0 < start) :
    K ^ ((steps.map Prod.fst).count true) ≤ start := by
  induction steps generalizing start with
  | nil => simp; omega
  | cons a rest ih =>
    rcases a with ⟨b,w⟩
    obtain ⟨pw,le,drop,valid⟩ := (show _ ∧ _ ∧ _ ∧ _ from ok)
    have tail := ih w valid pw
    cases b
    · simpa using Nat.le_trans tail le
    · simp only [List.map_cons,List.count_cons_self,Nat.pow_succ']
      exact Nat.le_trans (Nat.mul_le_mul_left _ tail) (drop rfl)

end LinearMatroid.ProxyBudget
