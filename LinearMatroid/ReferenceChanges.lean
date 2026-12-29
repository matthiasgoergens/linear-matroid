import LinearMatroid.BlockWalk

/-! Outside labels may be released, contracted from C or deleted from D.
Use the same persistence lemma in the reversed dual with C and D swapped. -/
namespace LinearMatroid.ReferenceChanges
open LocalOrder
variable {α : Type}

/-- Every actual contraction is allowed. All internal keys are free.
No independence assumption on either contraction. -/
theorem persist (M : Rank α) (C K A : Mask α) (allowed : Sub K C)
    (x : α) (hx : A x) (t : List α)
    (win : pick M C (fun y => ¬ C y) x t) : pick M K A x t := by
  refine ⟨hx, Rank.smaller ?_ win.2⟩
  intro y hy
  rcases hy with k | h
  · exact .inl (allowed y k)
  · by_cases c : C y
    · exact .inl c
    · exact .inr ⟨h.1,c⟩

/-- Ranks of the two full endpoint minors and internal anchor size a. -/
theorem bill (n m r c d l h a u v : Nat)
    (mn : m ≤ n) (rn : r ≤ n) (covered : n-m ≤ c+d)
    (pr : c+l+u = r) (du : d+(m-h)+v = n-r)
    (hm : h ≤ m) (la : l ≤ a) (ah : a ≤ h) :
    let delta := c+d-(n-m)
    h-l = delta+u+v ∧ (a-l+u)+(h-a+v)+delta = 2*(h-l) := by
  dsimp
  omega

/-- External winner counts of the two tests are bounded by the
remaining rank on each shore. -/
theorem capacity (n m c d p q s t : Nat)
    (covered : n-m ≤ c+d)
    (pr : c+s ≤ p) (du : d+t ≤ q) :
    (c+d-(n-m))+s+t ≤ p+q-(n-m) := by omega

/-- Changing permissions while retaining a common reference. -/
theorem sandwich (gap old delta u v i j : Nat)
    (a : gap = delta+u+v) (b : old = i+j)
    (lo : u ≤ i) (hi : v ≤ j) (nested : old ≤ gap) :
    old ≤ gap ∧ gap ≤ old+delta := by omega


/-- For a fixed reference in U(r,2r), b and a are the two internal
counts. Clearing denominators after replacing both by 2r gives the
bound m(2r-m)/(4r) on the expected gap. -/
theorem uniform (r a b : Nat) (ha : a ≤ r) (hb : b ≤ r) :
    (a+b)*(2*r-(a+b)) ≤ 2*(b*(r-a)+a*(r-b)) := by
  have e : (a+b)*(2*r-(a+b)) + (a+b)*(a+b) = (a+b)*(2*r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have f : b*(r-a)+b*a = b*r := by rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  have g : a*(r-b)+a*b = a*r := by rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have sq : 2*(a*b) ≤ a*a+b*b := by
    have aux (x y : Nat) (h : x ≤ y) : 2*(x*y) ≤ x*x+y*y := by
      have k := Nat.mul_le_mul_right (y-x) h
      rw [Nat.mul_sub, Nat.mul_sub] at k
      have l := Nat.mul_le_mul_left x h
      have m := Nat.mul_le_mul_left y h
      rw [Nat.mul_comm y x] at k m
      omega
    rcases Nat.le_total a b with h|h
    · exact aux a b h
    · rw [Nat.mul_comm a b, Nat.add_comm]
      exact aux b a h
  rw [Nat.add_mul a b (a+b), Nat.add_mul a b (2*r), Nat.mul_add, Nat.mul_add, Nat.mul_comm b a,
      Nat.mul_left_comm a 2 r, Nat.mul_left_comm b 2 r] at e
  rw [Nat.mul_comm b a] at f
  omega

end LinearMatroid.ReferenceChanges
