import LinearMatroid.LocalOrder

/-! Price lists are expensive first. R is the set already contracted. -/
namespace LinearMatroid.RandomSlots
open Classical LocalOrder
noncomputable section
variable {α : Type}

theorem sound {M : Rank α} {R : Mask α} {x : α} {t : List α}
    (h : pick M R allItems x t) : ¬ R x ∧ takeItem M allItems x t := by
  refine ⟨?_, trivial, Rank.smaller (fun _ hy => Or.inr hy) h.2⟩
  intro hx
  have e : add x (pool R allItems t) = pool R allItems t := by
    funext y
    apply propext
    exact ⟨fun h => h.elim (fun eq => eq.symm ▸ Or.inl hx) id, Or.inr⟩
  exact (Nat.ne_of_lt h.2) (congrArg M.r e.symm)

theorem nextCount (M : Rank α) (R : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    M.r R + tally (pick M R allItems) xs = M.r allItems := by
  have e : pool R allItems xs = allItems := by
    funext x; simp [pool,seen,full,allItems]
  simpa only [e] using total M R allItems xs

theorem prefixRank (M : Rank α) (xs : List α) :
    M.r (seen allItems xs) ≤ xs.length := by
  induction xs with
  | nil =>
    have h : seen (allItems : Mask α) [] = (fun _ => False) := by funext x; simp [seen]
    rw [h,M.zero]; exact Nat.le_refl _
  | cons x xs ih =>
    have e : seen allItems (x::xs) = add x (seen allItems xs) := by
      funext y; simp [seen,allItems,add]
    rw [e,List.length_cons]
    exact Nat.le_trans (M.step x _).2 (Nat.succ_le_succ ih)

/-- Summing n times the conditional probabilities along any prefix path.
The factor n is an upper bound for each remaining denominator. -/
def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => partialSum f i + f i

theorem triangle (f : Nat → Nat) (r k : Nat) (hk : k ≤ r)
    (h : ∀ i, i < k → r ≤ i + f i) :
    k * (2*r+1) ≤ 2 * partialSum f k + k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega) (fun i hi => h i (by omega))
    have := h k (by omega)
    rw [partialSum, Nat.succ_mul, Nat.succ_mul k (k+1), Nat.mul_succ k k]
    omega

theorem mass (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (path : Nat → List α) (len : ∀ i, (path i).length ≤ i)
    (dense : xs.length ≤ 2 * M.r allItems) :
    xs.length * xs.length ≤ 8 * partialSum
      (fun i => tally (pick M (seen allItems (path i)) allItems) xs) (M.r allItems) := by
  have a := triangle (fun i => tally (pick M (seen allItems (path i)) allItems) xs)
    (M.r allItems) (M.r allItems) (Nat.le_refl _) (by
      intro i _
      have := Nat.le_trans (prefixRank M (path i)) (len i)
      have := nextCount M (seen allItems (path i)) xs full
      omega)
  have b := Nat.mul_le_mul dense dense
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (M.r allItems) (2 * M.r allItems), Nat.mul_assoc] at a
  rw [Nat.mul_mul_mul_comm] at b
  omega

/-- Both the exact and approximate test use contexts between the endpoints. -/
def bit (M : Rank α) (x : α) (S : Mask α) : Nat :=
  if M.r S < M.r (add x S) then 1 else 0

theorem anti (M : Rank α) (x : α) {A B : Mask α} (h : Sub A B) :
    bit M x B ≤ bit M x A := by
  unfold bit
  split
  · next ht => simp [Rank.smaller h ht]
  · exact Nat.zero_le _

theorem bandErrors (M : Rank α) (x : α) (F D P : Nat → Mask α)
    (d : ∀ i, Sub (F i) (D i) ∧ Sub (D i) (F (i+1)))
    (p : ∀ i, Sub (F i) (P i) ∧ Sub (P i) (F (i+1))) (b : Nat) :
    partialSum (fun i => if bit M x (D i) = bit M x (P i) then 0 else 1) b ≤ 1 := by
  suffices partialSum (fun i => if bit M x (D i) = bit M x (P i) then 0 else 1) b +
      bit M x (F b) ≤ bit M x (F 0) by
    have : bit M x (F 0) ≤ 1 := by unfold bit; split <;> omega
    omega
  induction b with
  | zero => simp [partialSum]
  | succ i ih =>
    have := anti M x (d i).1
    have := anti M x (d i).2
    have := anti M x (p i).1
    have := anti M x (p i).2
    rw [partialSum]
    split <;> omega

theorem abstentions (M : Rank α) (x : α) (F : Nat → Mask α)
    (h : ∀ i, Sub (F i) (F (i+1))) (b : Nat) :
    partialSum (fun i => if bit M x (F i) = bit M x (F (i+1)) then 0 else 1) b ≤ 1 :=
  bandErrors M x F F (fun i => F (i+1))
    (fun i => ⟨fun _ a => a, h i⟩) (fun i => ⟨h i, fun _ a => a⟩) b

/-- Dual rank identities for the complementary contexts S and T
(excluding x), with |T| = k and full primal rank r. -/
theorem opposite (M N : Rank α) (x : α) (S T : Mask α) (k r : Nat)
    (a : N.r T + r = k + M.r (add x S))
    (b : N.r (add x T) + r = k + 1 + M.r S) :
    bit M x S + bit N x T = 1 := by
  have := M.step x S
  unfold bit
  split <;> split <;> omega

theorem score (n hits guesses falsePos errors : Nat)
    (massBound : n ≤ 8 * hits) (miss : hits + falsePos ≤ guesses + errors)
    (fp : falsePos ≤ errors) (budget : 1024 * errors ≤ n) :
    n + 32 * (96 * falsePos) ≤ 32 * guesses := by omega

end
end LinearMatroid.RandomSlots
