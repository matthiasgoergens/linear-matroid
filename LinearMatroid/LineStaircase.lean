import Std

/-! Rank discrepancy from the pair staircase under a line exclusion.
The order parameters count pairs, not individual labels. -/
namespace LinearMatroid.LineStaircase

/-- A dual rank-two contraction with at most q+1 parallel classes.
Every class complement (also omitting the loops) is a circuit.
Here sizes are padded with zeroes if necessary. -/
theorem shortCircuit (q t g loops : Nat) (sizes : List Nat)
    (length : sizes.length ≤ q+1) (nonempty : 0 < sizes.sum)
    (cap : sizes.sum + loops ≤ t+g+2)
    (scale : q*(g+1) ≤ t) :
    ∃ a ∈ sizes, 0 < a ∧ sizes.sum ≤ t+a := by
  apply Classical.byContradiction
  intro no
  have gt : t < sizes.sum := by
    have ex (l : List Nat) (pos : 0 < l.sum) : ∃ a ∈ l, 0 < a := by
      induction l with
      | nil => simp at pos
      | cons x l ih =>
        simp only [List.sum_cons] at pos
        by_cases h : 0 < x
        · exact ⟨x,by simp,h⟩
        obtain ⟨a,m,b⟩ := ih (by omega)
        exact ⟨a,by simp [m],b⟩
    obtain ⟨a,m,b⟩ := ex sizes nonempty
    exact Nat.lt_of_not_ge (fun h => no ⟨a,m,b,by omega⟩)
  let d := sizes.sum-t-1
  have bound (l : List Nat) (sub : l ⊆ sizes) : l.sum ≤ l.length*d := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have h := ih (fun y m => sub (by simp [m]))
      have le : x ≤ d := by
        apply Nat.le_of_not_gt
        intro bad
        unfold d at bad
        exact no ⟨x,sub (by simp),by omega,by omega⟩
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have u := Nat.le_trans (bound sizes (by intro x a; exact a))
    (Nat.mul_le_mul_right d length)
  rw [Nat.succ_mul] at u
  have := Nat.mul_le_mul_left q (show d ≤ g+1 by unfold d; omega)
  unfold d at *
  omega

/-- The compulsory second-half odds and all earlier choices already
pay for p+t ranks unless the desired extra loss occurred. -/
theorem poolRank (p i t e prev fixed whole : Nat)
    (budget : prev+i = p) (ind : fixed = prev+t)
    (cap : whole ≤ p+2*t+e) : whole-fixed ≤ t+(e+i) := by omega

theorem step (p i t prev fixed chosen : Nat)
    (old : prev+i ≤ p) (first : fixed ≤ prev+t) (second : chosen ≤ fixed+t)
    (bad : prev+i = p → fixed = prev+t → chosen < fixed+t) :
    chosen+(i+1) ≤ p+2*t := by omega

/-- Pairs consumed by i steps. -/
def used (q e i : Nat) := q * (i * (2*e+i+1))

theorem next (q e i : Nat) :
    used q e (i+1) = used q e i + 2 * (q*(e+i+1)) := by
  unfold used
  rw [Nat.mul_left_comm 2 q, ← Nat.mul_add q]
  congr 1
  rw [Nat.succ_mul,show 2*e+(i+1)+1 = (2*e+i+1)+1 by omega,Nat.mul_succ]
  omega

/-- State p i means some staircase basis of the first p pairs has
lost at least i ranks. Advance is the local pool argument. -/
theorem obstruction (q e f s : Nat) (State : Nat → Nat → Prop)
    (start : State 0 0)
    (advance : ∀ p i, State p i → p + 2*(q*(e+i+1)) ≤ s →
      State (p + 2*(q*(e+i+1))) (i+1))
    (limit : ∀ p i, State p i → i ≤ f) :
    s < q*((f+1)*(2*e+f+2)) := by
  have reach (i : Nat) (h : used q e i ≤ s) : State (used q e i) i := by
    induction i with
    | zero => simpa [used] using start
    | succ i ih =>
      rw [next] at h ⊢
      exact advance _ _ (ih (by omega)) h
  apply Classical.byContradiction
  intro h
  have a := reach (f+1) (by
    unfold used
    rw [show 2*e+(f+1)+1 = 2*e+f+2 by omega]
    omega)
  have := limit _ _ a
  omega

/-- Number of random coordinates before the current packet is b.
At most b+m staircase-independent labels can have occurred. -/
theorem lossCost (b m j prior losses : Nat)
    (room : j ≤ b+m) (r : prior+losses+1 = j) :
    losses+1-m ≤ b-prior := by omega

def tax (m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tax m j + (j+1-m)

theorem triangular (m a : Nat) :
    2 * tax m (m+a) ≥ a*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, tax, Nat.mul_add, Nat.succ_mul a,
        Nat.mul_succ a (a+1)]
    omega

theorem rare (m a s : Nat) (enough : 6*s ≤ a*a) (pos : 0 < a) :
    (2:Nat)^(3*s) < 2^(tax m (m+a)) := by
  have h := triangular m a
  rw [Nat.mul_succ] at h
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- The union over subsets and failure positions leaves at least i
bits of slack when a² ≥ 9i. -/
theorem dense (m a i : Nat) (wide : 9*i ≤ a*a) :
    2^(3*i) * 2^i ≤ (2:Nat)^tax m (m+a) := by
  have h := triangular m a
  rw [Nat.mul_succ] at h
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Binomial weight used to count sparse subsets, cleared of denominators. -/
theorem sparseBase : (65:Nat)^32 < 2 * 64^32 := by decide

theorem sparseCost (i b j prior : Nat) (early : 7*i ≤ 8*b)
    (few : 32*j ≤ i) (span : prior ≤ j) :
    3*i ≤ 4*(b-prior) := by omega

/-- The last failed label lies in pair i. A sparse failure would
be needed if the true rank u were too small. -/
theorem localise (i u loss : Nat) (few : loss ≤ u)
    (early : loss ≤ i) (dense : 64 ≤ i → loss*loss ≤ 16*i)
    (noSparse : 64 ≤ i → i ≤ 32*u) :
    loss*loss ≤ 512*u := by
  by_cases h : 64 ≤ i
  · have := dense h
    have := noSparse h
    omega
  · have z := Nat.mul_le_mul (show loss ≤ 512 by omega) few
    exact z

end LinearMatroid.LineStaircase
