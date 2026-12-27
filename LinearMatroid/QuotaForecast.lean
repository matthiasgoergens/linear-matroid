import LinearMatroid.Cover

/-! From noisy quota counts to errors over consecutive price ranges.
The input lists here are in cheap-first order. -/
namespace LinearMatroid.QuotaForecast
open Classical
noncomputable section
variable {α : Type}

def count (A : Mask α) (xs : List α) := sizeOfMask A xs

theorem append (A : Mask α) (xs ys : List α) :
    count A (xs ++ ys) = count A xs + count A ys := by
  induction xs with
  | nil => simp [count,sizeOfMask,tally]
  | cons x xs ih =>
    simp only [count,sizeOfMask,tally,List.cons_append] at *
    omega

def outside (S : Mask α) : Mask α := fun x => ¬ S x

def near (G S : Mask α) (k d : Nat) (xs : List α) :=
  k + count (outside S) xs ≤ count G xs + d

def mistake (G S : Mask α) : Mask α := fun x =>
  (G x ∧ S x) ∨ (¬ G x ∧ ¬ S x)

/-- A run predicts all labels outside S. At the first cut pay only
for later winners inside S, at the last only for earlier losers outside. -/
theorem runBound (G S : Mask α) (k a b : Nat) (pre run post : List α)
    (valid : count (fun x => G x ∧ S x) (pre ++ run ++ post) ≤ k)
    (start : near G S k a pre)
    (finish : near G S k b (pre ++ run)) :
    count (mistake G S) run ≤ a+b := by
  have balance (xs : List α) :
      count G xs + count (fun x => ¬ G x ∧ ¬ S x) xs =
      count (outside S) xs + count (fun x => G x ∧ S x) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [count,sizeOfMask,tally,outside] at *
      grind
  have split (xs : List α) :
      count (mistake G S) xs = count (fun x => G x ∧ S x) xs +
        count (fun x => ¬ G x ∧ ¬ S x) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [count,sizeOfMask,tally,mistake] at *
      grind
  have := balance pre
  have := balance (pre ++ run)
  unfold near at *
  rw [split]
  simp only [append] at *
  omega

/-- Scores approximate the quota bounds even at cuts between
sample points. An actual minimiser is empirically within 2D. -/
theorem plausible (actual estimate : α → Nat) (D : Nat)
    (lo : ∀ i, actual i ≤ estimate i + D)
    (hi : ∀ i, estimate i ≤ actual i + D)
    (w : α) (u : Nat) (best : ∀ i, actual w ≤ actual i + 2*u) (i : α) :
    estimate w ≤ estimate i + 2*(D+u) := by
  have := hi w
  have := lo i
  have := best i
  omega

theorem reliable (actual estimate : α → Nat) (D : Nat)
    (lo : ∀ i, actual i ≤ estimate i + D)
    (hi : ∀ i, estimate i ≤ actual i + D)
    (c : α) (d : Nat) (ok : ∀ i, estimate c ≤ estimate i + 2*d) (i : α) :
    actual c ≤ actual i + 2*D + 2*d := by
  have := lo c
  have := hi i
  have := ok i
  omega

/-- Charge one extra label per run if the final cut is
just before a sample label. -/
theorem ledger (D d : Nat) (costs : List Nat)
    (per : ∀ c ∈ costs, c ≤ (2*D+2*d) + (2*D+2*d) + 1) :
    costs.sum ≤ costs.length * (4*D+4*d+1) := by
  induction costs with
  | nil => simp
  | cons x xs ih =>
    have := per x (by simp)
    have := ih (fun c h => per c (by simp [h]))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- A witness within 2u of the exact optimum is admissible with
tolerance D+u. The algorithm need not know u. -/
theorem oracle (q h D d B u : Nat) (pos : 1 ≤ B)
    (chosen : q * (B+d) ≤ h * (B+(D+u))) :
    q * (4*D+4*d+1) * B ≤ h * (B+(D+u)) * (5*(B+D)) := by
  have b : (4*D+4*d+1)*B ≤ (B+d)*(5*(B+D)) := by
    have := Nat.mul_le_mul_left B pos
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_comm D B, Nat.mul_left_comm (B+d) 5, Nat.add_mul, Nat.mul_add B,
      Nat.mul_add d]
    omega
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left q b)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ chosen

end
end LinearMatroid.QuotaForecast
