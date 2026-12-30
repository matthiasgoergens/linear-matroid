import Std

/-! Sparse samples and the maximum excess demand on small sets. -/
namespace LinearMatroid.LocalOverload

/-- A minimal maximizing set lies in every other maximizer.
Only pairs of maximizers need to have admissible union. -/
theorem common {α : Type} (score : (α → Prop) → Int) (valid : (α → Prop) → Prop)
    (U V : α → Prop) (upper : ∀ W, valid W → score W ≤ score U)
    (minimal : ∀ W, valid W → score W = score U → (∀ x, W x → U x) →
      ∀ x, U x → W x)
    (eq : score V = score U)
    (meet : valid (fun x => U x ∧ V x)) (join : valid (fun x => U x ∨ V x))
    (super : score U + score V ≤
      score (fun x => U x ∧ V x) + score (fun x => U x ∨ V x)) :
    ∀ x, U x → V x := by
  have := upper _ join
  have := upper _ meet
  intro x hx
  exact (minimal _ meet (by omega) (fun _ p => p.1) x hx).2

/-- After undoing one sampled demand, even the new maximizing set
has strictly lower score if the element was in the common core. -/
theorem lose {α : Type} (score after : (α → Prop) → Int)
    (i : α) (V : α → Prop) (m : Int)
    (upper : score V ≤ m) (core : score V = m → V i)
    (mono : after V ≤ score V) (drop : V i → after V < score V) :
    after V + 1 ≤ m := by
  by_cases h : score V = m
  · have := drop (core h); omega
  · omega

/-- At least k sampled members per unit of positive overload.
d is q times nullity, u is the number of unsampled members. -/
theorem many (k d u s h : Nat) (small : (k+1)*d ≤ s+u)
    (positive : h+u ≤ d) : k*h ≤ s := by
  rw [Nat.add_mul, Nat.one_mul] at small
  have := Nat.mul_le_mul_left k (show h ≤ d by omega)
  omega

def falling (j : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling j k * (j-k)

theorem shift (j k : Nat) :
    j * falling (j-1) k = falling j k * (j-k) := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ← Nat.mul_assoc, ih, falling]
    rw [show j-1-k = j-(k+1) by omega]

/-- Layer totals can use a common denominator, e.g. all permutations.
Thinning from m to j costs at most the ratio of falling factorials. -/
theorem thin (a : Nat → Nat) (k j m : Nat) (kj : k ≤ j) (jm : j ≤ m)
    (step : ∀ i, j < i → i ≤ m → i * a (i-1) ≤ (i-k)*a i) :
    falling m k * a j ≤ falling j k * a m := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst j; exact Nat.le_refl _
  | succ m ih =>
    by_cases e : j = m+1
    · subst j; exact Nat.le_refl _
    have s := step (m+1) (by omega) (by omega)
    have h := ih (by omega) (fun i h e => step i h (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1-k by omega)
    calc
      _ = (m+1) * (falling m k * a j) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (m+1-k), ← shift, Nat.succ_sub_one, Nat.mul_assoc]
      _ ≤ (m+1) * (falling j k * a m) := Nat.mul_le_mul_left _ h
      _ = falling j k * ((m+1) * a m) := by rw [Nat.mul_left_comm]
      _ ≤ falling j k * ((m+1-k) * a (m+1)) := Nat.mul_le_mul_left _ s
      _ = _ := by rw [Nat.mul_left_comm]

end LinearMatroid.LocalOverload
