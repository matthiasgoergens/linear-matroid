import LinearMatroid.RankLadder

/-! Grid rounding on a finite lattice, allowing groups split by a flat. -/
namespace LinearMatroid.FlatScale

/-- For nested integer grids the two residues differ by at most
the difference in mesh sizes. -/
theorem residues (a p q : Nat) (hq : 0 < q) (dv : p ∣ q) :
    a % p ≤ a % q ∧ a % q - a % p ≤ q-p := by
  have hm := Nat.mod_mod_of_dvd a dv
  have hi := Nat.mod_lt a hq
  have he := Nat.mod_add_div (a % q) p
  rw [hm] at he
  obtain ⟨t,ht⟩ := dv
  have lt : p * ((a % q) / p) < p*t := by omega
  have l := Nat.lt_of_mul_lt_mul_left lt
  have l' := Nat.mul_le_mul_left p (show (a % q)/p + 1 ≤ t by omega)
  rw [Nat.mul_add, Nat.mul_one] at l'
  omega

/-- A strict coheight step doubles the exponential charge. -/
theorem decay (a b : Nat) (h : a < b) : 2^a + 2^a ≤ 2^b := by
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.pow_succ] at k
  omega

/-- For incomparable nodes the meet has greater coheight
than either node. Its charge alone covers both charges. -/
theorem strict (a b meet join : Nat) (x : a+a ≤ meet)
    (y : b+b ≤ meet) (j : 0 < join) :
    a+b+1 ≤ meet+join := by omega

/-- The worst contribution to the submodularity inequality is
the negative part of the mixed difference. Four endpoint values
which are zero or full all shrink by the same factor. -/
theorem intact (a b i j k l : Int) (hb : 0 ≤ b) (le : b ≤ a)
    (u : i = 0 ∨ i = 1) (v : j = 0 ∨ j = 1)
    (w : k = 0 ∨ k = 1) (x : l = 0 ∨ l = 1) :
    min 0 ((i+j-k-l)*a) ≤ min 0 ((i+j-k-l)*b) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    rcases w with rfl|rfl <;> rcases x with rfl|rfl <;> simp <;> omega

theorem split (a b c d i j k l t : Int) (p : 0 ≤ t)
    (ha : a-t ≤ i) (hb : b-t ≤ j) (hc : k ≤ c) (hd : l ≤ d) :
    min 0 (a+b-c-d) - 2*t ≤ min 0 (i+j-k-l) := by omega

/-- Nested upper estimates have a public common offset on each
coordinate. Once the offset is removed the free count range can
only get smaller. -/
theorem interval (q offset lo hi a b : Int)
    (l : lo ≤ offset + q*a) (u : offset + q*b ≤ hi) :
    q*(b-a) ≤ hi-lo := by
  rw [Int.mul_sub]
  omega

/-- In the separated quota family the early violation of A
forces too many elements outside B for any later violation. -/
theorem exclusive (quotaA quotaB rank insideA common outsideB : Nat)
    (sep : rank + common ≤ quotaA + quotaB)
    (count : insideA ≤ common + outsideB)
    (early : quotaA < insideA) (late : quotaB + outsideB < rank) :
    False := by omega

/-- The total count and each private capped-row count are rounded
down independently. An active cap only replaces the uniform bit. -/
theorem regroup (t c a b : Int) (u : a = 0 ∨ a = 1)
    (v : b = 0 ∨ b = 1) :
    let loss := (t-c)*a+c*b - 2*((t/2-c/2)*a+(c/2)*b)
    (-1) ≤ loss ∧ loss ≤ 1 := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp <;> omega

end LinearMatroid.FlatScale
