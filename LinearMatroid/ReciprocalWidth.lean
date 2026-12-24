import Std

namespace LinearMatroid.ReciprocalWidth

/-- Positions in the hidden strict order, with winners first on
every exchange edge. -/
def reciprocal (E : Nat → Nat → Prop) (x b : Nat) :=
  E x b ∧ (∀ y, E x y → b ≤ y) ∧ (∀ z, E z b → z ≤ x)

theorem inside (E : Nat → Nat → Prop) (forward : ∀ x b, E x b → x < b)
    (x b : Nat) (edge : E x b) :
    ∃ i j, x ≤ i ∧ j ≤ b ∧ reciprocal E i j := by
  by_cases a : ∀ y, E x y → b ≤ y
  · by_cases d : ∀ z, E z b → z ≤ x
    · exact ⟨x,b,by omega,by omega,edge,a,d⟩
    simp only [Classical.not_forall] at d
    obtain ⟨z,e,h⟩ := d
    obtain ⟨i,j,u,v,w⟩ := inside E forward z b e
    exact ⟨i,j,by omega,v,w⟩
  simp only [Classical.not_forall] at a
  obtain ⟨y,e,h⟩ := a
  obtain ⟨i,j,u,v,w⟩ := inside E forward x y e
  exact ⟨i,j,u,by omega,w⟩
termination_by b-x
decreasing_by all_goals have := forward x b edge; omega

/-- Any finite tail of median levels from width 2^k onwards.
Level bounds are in label counts, without rounding upwards. -/
theorem tail (n m k : Nat) (levels : List Nat)
    (cap : ∀ i, 2^(k+i) * levels.getD i 0 ≤ m*n) :
    2^k * levels.sum ≤ 2*(m*n) := by
  induction levels generalizing k with
  | nil => simp
  | cons a t ih =>
    have h : 2^k * a ≤ m*n := by simpa [List.getD] using cap 0
    have ht := ih (k+1) (by
      intro i
      rw [show k+1+i = k+(i+1) by omega]
      simpa [List.getD] using cap (i+1))
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at ht
    rw [List.sum_cons,Nat.mul_add]
    omega

end LinearMatroid.ReciprocalWidth
