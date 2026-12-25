import LinearMatroid.CrossingReport

namespace LinearMatroid.NestedReports

/-- The earlier cut range [a+1,b] and the current [l+1,h]
contain the date s. A narrower public range [p,q] from all
eligible sources still contains s. If neither endpoint identifies
the current bin, the current range is strictly interior. -/
theorem interior (a b p q l h s : Nat)
    (low : a < p) (high : q ≤ b) (common : p ≤ s ∧ s ≤ q)
    (target : l < s ∧ s ≤ h)
    (left : ¬(l < p ∧ p ≤ h)) (right : ¬(l < q ∧ q ≤ h)) :
    a < l ∧ h < b ∧ p ≤ l ∧ h < q := by omega

/-- Earlier resolved upper endpoints give lower bounds on the date. -/
theorem resolved (b p l h s : Nat)
    (cover : b < p) (valid : p ≤ s) (target : l < s ∧ s ≤ h)
    (miss : ¬(l < p ∧ p ≤ h)) : b < l := by omega

/-- A date cutting a bin identifies exactly one bin. -/
theorem unique (a b l h t : Nat) (disjoint : b < l ∨ h < a)
    (one : a < t ∧ t ≤ b) : ¬(l < t ∧ t ≤ h) := by omega

/-- Bound the size of the list of heavy bins using only counts.
The list stores masses after intersecting with the common range. -/
theorem heavy (mass K : Nat) (xs : List Nat) (pos : 0 < mass)
    (total : xs.sum ≤ mass) (large : ∀ x ∈ xs, mass ≤ K*x) :
    xs.length ≤ K := by
  have aux : ∀ ys : List Nat, (∀ y ∈ ys, mass ≤ K*y) →
      ys.length * mass ≤ K * ys.sum := by
    intro ys h
    induction ys with
    | nil => simp
    | cons y ys ih =>
      specialize ih (fun x hx => h x (by simp [hx]))
      have := h y (by simp)
      rw [List.length_cons,List.sum_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (aux xs large) (Nat.mul_le_mul_left K total)) pos

/-- On a chronological chain every consecutive shortcut failure
shrinks the mass by a factor K. -/
theorem chain (f : Nat → Nat) (K n : Nat)
    (drop : ∀ i, i < n → K * f (i+1) < f i) :
    K^n * f n ≤ f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (drop n (by omega))))
      (ih (fun i h => drop i (by omega)))

/-- P targets, E path edges, D all residuals. The causal message
allows 65536c bits to name a heavy bin plus masks and tags. -/
theorem bill (n P E D J R T : Nat)
    (force : 2^20*P ≤ 8*n + J + 65542*P + 2*E)
    (paths : E ≤ 2^16*P)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) :
    2^14*n < D ∧ 2^24*P < D := by omega

end LinearMatroid.NestedReports
