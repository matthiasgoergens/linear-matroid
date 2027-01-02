import Std

/-! A triangular binary construction and a bound for capped products.
Indices start at one. Coordinate zero is the common initial column. -/
namespace LinearMatroid.DyadicPrices

def Y (i a : Nat) : Prop :=
  a = 0 ∨ a = i ∨ ∃ j : Nat, i = a + 2^j

theorem support {i a : Nat} (h : Y i a) : a ≤ i := by
  rcases h with h | h | ⟨j,h⟩
  · omega
  · omega
  exact h ▸ Nat.le_add_right ..

/-- In a block after the first b coordinates are contracted, right
half column i has leftmost nonzero entry i - 2^k. -/
theorem pivot (b k i : Nat) (lo : b+2^k < i) (hi : i ≤ b+2^k+2^k) :
    Y i (i-2^k) ∧ ∀ a, b < a → Y i a → i-2^k ≤ a := by
  refine ⟨Or.inr (Or.inr ⟨k,by omega⟩),?_⟩
  intro a ha h
  rcases h with h | h | ⟨j,h⟩
  · omega
  · omega
  by_cases e : j ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j by omega)
  rw [Nat.pow_succ] at this
  omega

theorem least (y : Nat → Prop) (i : Nat) (hi : y i) :
    ∃ j, y j ∧ ∀ k, y k → j ≤ k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ k, k < i ∧ y k
    · obtain ⟨k,lt,hk⟩ := h
      exact ih k lt hk
    exact ⟨i,hi,fun k hk => Nat.le_of_not_gt (fun lt => h ⟨k,lt,hk⟩)⟩

/-- Every nonempty selection of right-half columns (X and Y)
has a coordinate above b with exactly one contributor. -/
theorem witness (b k : Nat) (x y : Nat → Prop)
    (hx : ∀ i, x i → b+2^k < i ∧ i ≤ b+2^k+2^k)
    (hy : ∀ i, y i → b+2^k < i ∧ i ≤ b+2^k+2^k)
    (sel : (∃ i, x i) ∨ (∃ i, y i)) :
    ∃ a, b < a ∧ a ≤ b+2^k+2^k ∧
      ((x a ∧ ∀ i, y i → ¬ Y i a) ∨ (¬ x a ∧ ∃ i, (y i ∧ Y i a) ∧ ∀ j, y j ∧ Y j a → j = i)) := by
  classical
  by_cases nonempty : ∃ i, y i
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨i,yi,mi⟩ := least y z hz
    obtain ⟨l,h⟩ := hy i yi
    refine ⟨i-2^k,by omega,by omega,Or.inr ⟨?_,i,⟨yi,(pivot b k i l h).1⟩,?_⟩⟩
    · intro t
      have := hx _ t
      omega
    intro j hj
    have le : i ≤ j := mi j hj.1
    have g := hy j hj.1
    have := (pivot b k j g.1 g.2).2 _ (by omega) hj.2
    omega
  obtain ⟨i,h⟩ := sel.resolve_right nonempty
  have := hx i h
  exact ⟨i,by omega,by omega,Or.inl ⟨h, fun j hj => False.elim (nonempty ⟨j,hj⟩)⟩⟩


/-- Take a = 1/(16C) and B = 16 C times the maximum contribution. -/
theorem point (u v z a B : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ B) (product : z ≤ u*v) (cap : z ≤ B*a) :
    z ≤ a*v + B*u := by
  by_cases h : u ≤ a
  · have := Rat.mul_le_mul_of_nonneg_right h hv
    have := Rat.mul_nonneg hb hu
    grind
  have := Rat.mul_le_mul_of_nonneg_left (show a ≤ u by grind) hb
  have := Rat.mul_nonneg ha hv
  grind

variable {α : Type}
def mass (xs : List α) (w : α → Rat) := (xs.map w).sum

theorem scale (xs : List α) (u v z : α → Rat) (a B : Rat)
    (h : ∀ x ∈ xs, z x ≤ a*v x + B*u x) :
    mass xs z ≤ a*mass xs v + B*mass xs u := by
  induction xs with
  | nil => simp [mass]; grind
  | cons x xs ih =>
    have := h x (by simp)
    have tail := ih (fun y m => h y (by simp [m]))
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem allScales (blocks : List (List α)) (u : α → Rat) (B gap : Rat)
    (h : ∀ xs ∈ blocks, gap ≤ B * mass xs u) :
    (blocks.length : Rat)*gap ≤ B * mass blocks.flatten u := by
  induction blocks with
  | nil => simp [mass]
  | cons xs rest ih =>
    have := h xs (by simp)
    have tail := ih (fun ys m => h ys (by simp [m]))
    simp only [List.length_cons,List.flatten_cons,mass,List.map_append,List.sum_append,
      Rat.natCast_add] at *
    grind

/-- Truth and prediction induce initial segments of yes tests.
Every violation reverses the same boundary comparison. -/
theorem boundary (pred truth : Nat → Prop) (bad : ∃ j, ¬ pred j)
    (down : ∀ i j, i ≤ j → truth j → truth i) :
    ∃ i, ¬ pred i ∧ (∀ k, ¬ pred k → i ≤ k) ∧
      ((∃ j, truth j ∧ ¬ pred j) → truth i) := by
  obtain ⟨k,hk⟩ := bad
  obtain ⟨i,hi,first⟩ := least (fun x => ¬ pred x) k hk
  refine ⟨i,hi,first,?_⟩
  rintro ⟨j,hj,h⟩
  exact down i j (first j h) hj

end LinearMatroid.DyadicPrices
