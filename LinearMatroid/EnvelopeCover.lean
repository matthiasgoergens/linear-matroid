import LinearMatroid.FractionalClaims

/-! Multiplicities encode rational weights after clearing a common denominator.
Only false positives and the total predicted sizes need to be charged. -/
namespace LinearMatroid.EnvelopeCover
open Classical ChainClaims
noncomputable section
variable {α ι : Type}

theorem balance (xs : List α) (g p : α → Prop) :
    count xs (fun x => ¬ (g x ↔ p x)) + count xs p =
      count xs g + 2 * count xs (fun x => p x ∧ ¬g x) := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    unfold count at *
    by_cases a : g x <;> by_cases b : p x <;> simp [a,b] at * <;> omega

theorem covered (xs : List α) (js : List ι) (u : ι → α → Prop)
    (g : α → Prop) (m : Nat) (h : ∀ x ∈ xs, count js (fun i => u i x) = m) :
    (js.map fun i => count xs (fun x => u i x ∧ g x)).sum = m * count xs g := by
  rw [FractionalClaims.transpose js xs (fun i x => u i x ∧ g x)]
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons,ht]
    by_cases a : g x
    · simp only [a,and_true,hx]
      simp [count,a,Nat.mul_add,Nat.add_comm]
    · simp [count,a]

theorem bill (xs : List α) (js : List ι) (u p : ι → α → Prop)
    (g : α → Prop) (k : ι → Nat) (m : Nat)
    (h : ∀ x ∈ xs, count js (fun i => u i x) = m)
    (inside : ∀ i x, p i x → u i x)
    (cost : ∀ i ∈ js, count xs (fun x => p i x ∧ ¬g x) ≤ k i) :
    (js.map fun i => count xs (fun x => ¬ ((u i x ∧ g x) ↔ p i x))).sum +
      (js.map fun i => count xs (p i)).sum ≤
      m * count xs g + 2 * (js.map k).sum := by
  rw [← covered xs js u g m h]
  clear h
  induction js with
  | nil => simp
  | cons i js ih =>
    have rest := ih fun j hj => cost j (by simp [hj])
    have e := balance xs (fun x => u i x ∧ g x) (p i)
    have eq : (fun x => p i x ∧ ¬ (u i x ∧ g x)) = (fun x => p i x ∧ ¬g x) := by
      funext x
      have := inside i x
      apply propext
      grind
    rw [eq] at e
    have := cost i (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

end
end LinearMatroid.EnvelopeCover
