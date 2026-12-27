import LinearMatroid.SlotTransfer

/-! The two types of mistakes at one price prefix. -/
namespace LinearMatroid.SlotTransfer
open Classical IdealGap
variable {α : Type}

/-- F is forced, X is present and active, D is a public priority prefix.
W extends the local prediction by a basis of F. -/
theorem priority (M : Rank α) (xs : List α) (F X D W G : Mask α)
    (dis : ∀ x, F x → ¬ D x)
    (good : hits xs G (fun x => F x ∨ D x) ≤ M.r (fun x => F x ∨ D x))
    (localTight : M.r (fun x => F x ∨ D x) = hits xs W (fun x => F x ∨ D x))
    (opt : M.r (fun x => F x ∨ X x) = hits xs G (fun x => F x ∨ X x)) :
    M.r (fun x => F x ∨ X x) ≤ hits xs W (fun x => F x ∨ X x) +
      (sizeOfMask (fun x => X x ∧ G x ∧ ¬ D x) xs +
       sizeOfMask (fun x => D x ∧ ¬ X x ∧ ¬ G x) xs) := by
  have c (ys : List α) : hits ys G (fun x => F x ∨ X x) + hits ys W (fun x => F x ∨ D x) ≤
      hits ys W (fun x => F x ∨ X x) + hits ys G (fun x => F x ∨ D x) +
      (sizeOfMask (fun x => X x ∧ G x ∧ ¬ D x) ys +
       sizeOfMask (fun x => D x ∧ ¬ X x ∧ ¬ G x) ys) := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have := dis x
      simp only [hits,sizeOfMask,tally] at *
      grind
  have := c xs
  omega

/-- A pair of inputs differing at one hidden orientation forces at
least one error or a direct comparison. -/
theorem flip (hit₀ hit₁ err₀ err₁ : Bool)
    (same : hit₀ = false → hit₁ = false → err₀ ≠ err₁)
    (sync : hit₀ = hit₁) :
    2 ≤ hit₀.toNat + hit₁.toNat + 2 * (err₀.toNat + err₁.toNat) := by
  subst hit₁
  cases hit₀ <;> cases err₀ <;> cases err₁ <;> simp_all

def permutations : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * permutations n

/-- Each of t distinct identified pairs removes one choice from
the remaining permutation. -/
theorem factorialSaving (n t a : Nat) (le : a+t ≤ n+1) (tn : t ≤ n) :
    a^t * permutations (n-t) ≤ permutations n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := ih (by omega) (by omega)
    have ne : n-t = (n-(t+1))+1 := by omega
    rw [ne,permutations,← Nat.mul_assoc] at e
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) e
end LinearMatroid.SlotTransfer
