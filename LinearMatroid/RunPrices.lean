import LinearMatroid.LocalPrices

/-! Localise a range minimum by either endpoint, or from a common
point of a dyadic length class. -/
namespace LinearMatroid.RunPrices

def owns (p : Nat → Nat) (l r i : Nat) :=
  l ≤ i ∧ i ≤ r ∧ ∀ j, l ≤ j → j ≤ r → p i ≤ p j

/-- The two possible records of an interval passing through c. -/
theorem pivot {p : Nat → Nat} {l r i c : Nat}
    (h : owns p l r i) (a : l ≤ c) (b : c ≤ r) :
    owns p l c i ∨ owns p c r i := by
  rcases Nat.le_total i c with u|u
  · exact .inl ⟨h.1,u,fun j x y => h.2.2 j x (Nat.le_trans y b)⟩
  · exact .inr ⟨u,h.2.1,fun j x y => h.2.2 j (Nat.le_trans a x) y⟩

/-- Sorting right endpoints yields monotone running minima. -/
theorem right {p : Nat → Nat} {c r s i j : Nat}
    (h : owns p c r i) (k : owns p c s j) (le : r ≤ s) :
    p j ≤ p i := k.2.2 i h.1 (Nat.le_trans h.2.1 le)

theorem left {p : Nat → Nat} {c l m i j : Nat}
    (h : owns p l c i) (k : owns p m c j) (le : m ≤ l) :
    p j ≤ p i := k.2.2 i (Nat.le_trans le h.1) h.2.1

/-- A dyadic cell of left endpoints has a common row. Its end c
lies fewer than two widths to the right of any possible owner,
and the owner lies fewer than two widths to its right. -/
theorem cell {p : Nat → Nat} {l r i a d : Nat}
    (h : owns p l r i) (lo : a ≤ l) (hi : l < a+d)
    (small : d ≤ r+1-l) (big : r+1-l < 2*d) :
    l ≤ a+d-1 ∧ a+d-1 ≤ r ∧ a ≤ i ∧ i < a+3*d := by
  obtain ⟨u,v,_⟩ := h
  omega

/-- Boundary chunks add at most two to length divided by capacity. -/
theorem chunks (a b d : Nat) (le : a ≤ b) (pos : 0 < d) :
    b / d + 1 - a / d ≤ (b-a+1) / d + 2 := by
  have u := Nat.div_add_mod a d
  have v := Nat.div_add_mod (b-a+1) d
  have r := Nat.mod_lt a pos
  have s := Nat.mod_lt (b-a+1) pos
  have k : b / d < a / d + (b-a+1) / d + 2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add, Nat.mul_two]
    omega
  have z := Nat.zero_le ((b-a+1) / d)
  omega

/-- A smaller child gets at most half the token mass. When an
endpoint is charged in the small case there is a second bound. -/
theorem descent (l r w B h : Nat) (small : min l r ≤ B*h*h*h) :
    2 * min l r ≤ l+r+w ∧ min l r ≤ B*h*h*h := by omega
end LinearMatroid.RunPrices
