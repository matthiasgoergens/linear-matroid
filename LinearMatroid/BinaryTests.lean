import Std

/-! Adaptive elimination for grouped ranks. Counts refer to the original order. -/
namespace LinearMatroid.BinaryTests

/-- Local marginal against the other circuit members dominates the actual
gain against all predecessors, even if other keys were already removed. -/
theorem latest {α : Type} (F : (α → Prop) → Nat)
    (dr : ∀ (A B : α → Prop) (x : α), (∀ y, A y → B y) → ¬ B x →
      F (fun y => B y ∨ y = x) + F A ≤ F (fun y => A y ∨ y = x) + F B)
    (C P : α → Prop) (x : α) (hx : C x) (fresh : ¬ P x)
    (last : ∀ y, C y → y ≠ x → P y)
    (cap : Nat) (h : F C ≤ F (fun y => C y ∧ y ≠ x) + cap) :
    F (fun y => P y ∨ y = x) ≤ F P + cap := by
  have step := dr (fun y => C y ∧ y ≠ x) P x (fun y hy => last y hy.1 hy.2) fresh
  have eq : (fun y => (C y ∧ y ≠ x) ∨ y = x) = C := by
    funext y
    apply propext
    by_cases e : y = x
    · simp [e, hx]
    · simp [e]
  rw [eq] at step
  omega

def minority (q : Nat) (xs : List Nat) : Nat :=
  (xs.map fun x => min x (q-x)).sum

/-- At gap at least q/(a+1), the discarded weight is at most
a times the discarded minority mass. -/
theorem discarded (q a : Nat) (ha : 1 ≤ a) (xs : List Nat)
    (gap : ∀ x ∈ xs, x ≤ a*(q-x)) : xs.sum ≤ a * minority q xs := by
  induction xs with
  | nil => simp [minority]
  | cons x xs ih =>
    have one : x ≤ a * min x (q-x) := by
      rcases Nat.le_total x (q-x) with h | h
      · rw [Nat.min_eq_left h]
        exact Nat.le_mul_of_pos_left x ha
      · rw [Nat.min_eq_right h]
        exact gap x (by simp)
    have rest := ih (fun y hy => gap y (by simp [hy]))
    change x + xs.sum ≤ a * (min x (q-x) + minority q xs)
    rw [Nat.mul_add]
    omega

/-- Forecast zero on discarded keys and q on survivors. Only the
number of survivors and total rank matter at termination. -/
theorem forecast (q a b : Nat) (ha : 1 ≤ a) (gone live : List Nat)
    (gap : ∀ x ∈ gone, x ≤ a*(q-x))
    (bounds : ∀ x ∈ live, x ≤ q)
    (stop : live.length*q ≤ gone.sum + live.sum + b) :
    gone.sum + (live.map fun x => q-x).sum ≤ b + 2*(a * minority q gone) := by
  have charge := discarded q a ha gone gap
  have mass : (live.map fun x => q-x).sum + live.sum = live.length*q := by
    clear stop
    induction live with
    | nil => simp
    | cons x xs ih =>
      have h := bounds x (by simp)
      have t := ih (fun y hy => bounds y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  omega

/-- Unnormalised mixture. One copy of each of L old witnesses,
and mL+1 copies of each of s guard orders. -/
theorem mixture (m L s guards old : Nat)
    (cases : (s*m+1 ≤ guards) ∨ (s*m ≤ guards ∧ L*m+1 ≤ old)) :
    ((m*L+1)*s+L)*m+1 ≤ (m*L+1)*guards+old := by
  rcases cases with low | ⟨low, high⟩
  · have h := Nat.mul_le_mul_left (m*L+1) low
    grind
  · have h := Nat.mul_le_mul_left (m*L+1) low
    grind

end LinearMatroid.BinaryTests
