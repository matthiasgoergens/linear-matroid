import Std

/-! Local monotone prices on a binary layout. -/
namespace LinearMatroid.PriceSpan

/-- Consecutive ranks leave exactly one legal integer price. -/
theorem forced (r p q : Nat) (a : r ≤ p) (b : p ≤ q) (c : q < r+1) :
    p = r ∧ q = r := by omega

/-- Reversing a prefix followed by a suffix puts the reversed suffix
in front. Bits here are in most significant first order. -/
def value (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * value base xs

theorem append (xs ys : List Nat) :
    value 2 (xs ++ ys) = value 2 xs + 2^xs.length * value 2 ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append,value,List.length_cons,ih,Nat.pow_succ,
      Nat.mul_add,Nat.add_assoc]
    rw [Nat.mul_comm (2^xs.length) 2, Nat.mul_assoc]

/-- When high digits differ they fix the comparison. -/
theorem high (u v a b k : Nat) (low : u < k)
    (le : v + k*b ≤ u + k*a) : b ≤ a := by
  apply Nat.le_of_not_gt
  intro h
  have z := Nat.mul_le_mul_left k (show a+1 ≤ b by omega)
  rw [Nat.mul_succ] at z
  omega

/-- A monotone traversal of distinct cells takes at most rows plus
columns steps. For a descending column traversal reverse its labels. -/
theorem grid (xs : List (Nat × Nat)) (rows cols : Nat)
    (bound : ∀ a ∈ xs, a.1 < rows ∧ a.2 < cols)
    (path : xs.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a ≠ b)) :
    xs.length ≤ rows + cols := by
  have mono : (xs.map (fun a => a.1+a.2)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    apply path.imp
    intro a b h
    have diff : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_cases e : a.1 = b.1
      · exact Or.inr fun f => h.2.2 (Prod.ext e f)
      exact Or.inl e
    omega
  have nd : (xs.map (fun a => a.1+a.2)).Nodup := mono.imp (by intro a b h; omega)
  have sub : xs.map (fun a => a.1+a.2) ⊆ List.range (rows+cols) := by
    intro x m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    rw [List.mem_range]
    have := bound a ma
    omega
  simpa using List.Nodup.length_le_of_subset nd sub

/-- Subtrees at distance g have their first positions separated
by at least g full lower bounds on subtree length. -/
theorem spans (s h t g : Nat) (fit : (g+1)*(h*t) ≤ s) :
    g*(h*t) + h*t ≤ s := by simpa [Nat.succ_mul] using fit

end LinearMatroid.PriceSpan
