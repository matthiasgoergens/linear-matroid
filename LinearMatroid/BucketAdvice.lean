import Std

/-! Certified approximate multiselection from an unreliable bucket menu.
All finite mass inequalities can use a common denominator. -/
namespace LinearMatroid.BucketAdvice

/-- A balanced chain test or an adjacent pair of endpoints capturing
at least half the mass. Slot probabilities are discrete differences
of successive tail masses. -/
theorem slot (n m : Nat) (tail : Nat → Nat)
    (start : tail 0 = m) (last : tail (n+1) = 0) (pos : 0 < m) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ m ≤ 4*tail i ∧ 4*tail i ≤ 3*m) ∨
    (∃ i, i ≤ n ∧ m ≤ 2*(tail i - tail (i+1))) := by
  suffices ∀ k i, i+k = n+1 → 3*m < 4*tail i →
      (∃ j, 1 ≤ j ∧ j ≤ n ∧ m ≤ 4*tail j ∧ 4*tail j ≤ 3*m) ∨
      (∃ j, j ≤ n ∧ m ≤ 2*(tail j - tail (j+1))) by
    exact this (n+1) 0 (by omega) (by omega)
  intro k
  induction k with
  | zero => intro i eq h; simp at eq; subst i; omega
  | succ k ih =>
    intro i eq h
    by_cases a : 3*m < 4*tail (i+1)
    · exact ih (i+1) (by omega) a
    by_cases b : m ≤ 4*tail (i+1)
    · have ne : i ≠ n := by intro e; subst i; omega
      left; exact ⟨i+1,by omega,by omega,b,by omega⟩
    right; exact ⟨i,by omega,by omega⟩

/-- A query is ambiguous given the latent advice only on endpoint
deletions or a bucket collision. Use 4/5 as a lower bound for
binary entropy on [1/4,3/4], measured in bits. -/
theorem balanced (mass deletedL deletedR same info : Nat)
    (l : 3*deletedL ≤ mass) (r : 3*deletedR ≤ mass)
    (entropy : 4*mass ≤ 5*(info + deletedL + deletedR + same)) :
    2*mass ≤ 15*(info+same) := by omega

/-- The partition used for the output is allowed to discard anchors
after a slot has been located. Shrinking a chain cannot invalidate
a certified relation to a surviving anchor. -/
theorem shrink {α : Type} (less : α → α → Prop) (x : α) (a b : List α)
    (lo : List α) (hi : List α) (l : lo ⊆ a) (r : hi ⊆ b)
    (left : ∀ y ∈ a, less y x) (right : ∀ y ∈ b, less x y) :
    (∀ y ∈ lo, less y x) ∧ (∀ y ∈ hi, less x y) :=
  ⟨fun y h => left y (l h), fun y h => right y (r h)⟩

/-- At a random sample rate 1/b, the expected number of directed
same-bucket pairs with sampled second endpoint is at most n. -/
theorem collisions (b : Nat) (sizes : List Nat) (small : ∀ s ∈ sizes, s ≤ b) :
    (sizes.map (fun s => s*(s-1))).sum ≤ sizes.sum*b := by
  induction sizes with
  | nil => simp
  | cons a t ih =>
    have x := small a (by simp)
    have h := ih (fun y hy => small y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left a (by omega)) h

/-- Long retained gaps have a deficient half-interval starting or
ending at any fixed label in them. The cutoffs count that label. -/
theorem deficient (b len hits left right : Nat)
    (long : 4*b*hits < len) (cover : len ≤ left+right) :
    (len ≤ 2*left ∧ 2*b*hits < left) ∨
    (len ≤ 2*right ∧ 2*b*hits < right) := by
  rw [Nat.mul_assoc] at long
  simp only [Nat.mul_assoc]
  omega

/-- Decisions on gaps use conditional masses, without seeing where
retired anchors belong. The visible size g is fixed at this transcript. -/
theorem gap (g total crowded sparse : Nat) (split : total = crowded + sparse) :
    (15*total ≤ 16*crowded → 15*(total*g) ≤ 16*(crowded*g)) ∧
    (16*crowded < 15*total → total*(g*g) ≤ 16*(sparse*(g*g))) := by
  constructor
  · intro h
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right g h
  · intro h
    have a : total ≤ 16*sparse := by omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (g*g) a

theorem discard (b h dropped anchors gaps : Nat)
    (threshold : dropped ≤ 3*h) (sample : b*anchors ≤ 3*h)
    (charge : 15*gaps ≤ 16*(4*b*anchors)) :
    dropped + gaps ≤ 16*h := by
  rw [Nat.mul_assoc 4 b anchors] at charge
  omega

/-- The two endpoint solutions certify enough labels to recur.
Here size and errors are scaled expected counts. -/
theorem residual (n h omitted live : Nat)
    (small : 64*h ≤ n) (loss : omitted ≤ 16*h)
    (boundary : live ≤ 2*omitted) : 2*live ≤ n := by omega

end LinearMatroid.BucketAdvice
