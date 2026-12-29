import LinearMatroid.KeySeal

/-! Trading a higher key price for a lower count-error price.
All charges may be expressed in common integral units. -/
namespace LinearMatroid.PriceRounds

/-- Limit the group cap by average volume, rounding upward. -/
theorem cap (m u V M w : Nat) (nonempty : u ≤ V) (positive : 0 < w)
    (small : w*u ≤ V+u) (pack : w*m ≤ w*u+V)
    (choice : w = M ∨ V ≤ w*u) :
    w*m ≤ 3*V ∧ M*m ≤ 2*M*u+V := by
  refine ⟨by omega, ?_⟩
  rcases choice with rfl | h
  · rw [Nat.mul_assoc]; omega
  · have e : m ≤ 2*u := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega) positive
    have := Nat.mul_le_mul_left M e
    grind

def weight (s : Nat) := 2 ^ (s/2)
def tail (s : Nat) := 4 * (s+3)

theorem depth (s : Nat) :
    weight s * weight s ≤ 2^s ∧
    (s+1)*weight (s+2) + tail (s+2)*weight s ≤ tail s * weight (s+2) := by
  have h : weight (s+2) = 2 * weight s := by
    unfold weight
    rw [show (s+2)/2 = s/2 + 1 by omega, Nat.pow_succ']
  refine ⟨(CoreRepair.schedule s).1, ?_⟩
  rw [h]
  unfold tail
  grind

/-- Sum along one parity of the thinning depths. -/
theorem series (s n : Nat) (cost : Nat → Nat) (base : Nat)
    (h : ∀ j, cost j * weight (s+2*j) ≤ base * (s+2*j+1)) :
    ((List.range n).map cost).sum * weight s ≤ base * tail s := by
  induction n generalizing s cost with
  | zero => simp
  | succ n ih =>
    have step : ∀ j, cost (j+1) * weight (s+2+2*j) ≤ base * (s+2+2*j+1) := by
      intro j
      rw [show s+2+2*j = s+2*(j+1) by omega]
      exact h (j+1)
    have rest := ih (s+2) (fun j => cost (j+1)) step
    have first : cost 0 * weight s ≤ base * (s+1) := by simpa using h 0
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < weight (s+2) from Nat.pow_pos (by decide))
    have a := Nat.mul_le_mul_right (weight (s+2)) first
    have b := Nat.mul_le_mul_right (weight s) rest
    have c := Nat.mul_le_mul_left base (depth s).2
    simp only [Function.comp_def, Nat.succ_eq_add_one]
    grind

/-- Iterating with an additive floor in the error coefficient. -/
theorem rounds (a b : Nat → Nat) (g C Q t : Nat)
    (large : 1 ≤ C) (q : 2*C*2^t ≤ Q)
    (start : a 0 ≤ g)
    (step : ∀ i < t, a (i+1) ≤ C*(a i + g) ∧
      Q*b (i+1) ≤ C*(b i + b 0 / 2^(t*t))) :
    a t ≤ (2*C)^t*g ∧ 2^(t*t)*b t ≤ b 0 := by
  have aux (i : Nat) (hi : i ≤ t) :
      a i ≤ (2*C)^i*g ∧ 2^(t*i)*b i ≤ b 0 := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      obtain ⟨sa,sb⟩ := step i hi
      have hg := Nat.mul_le_mul_right g (Nat.one_le_pow i (2*C) (by omega))
      have hd := Nat.le_trans (Nat.mul_le_mul_right (b 0 / 2^(t*t))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left t (show i ≤ t by omega))))
        (Nat.mul_div_le (b 0) (2^(t*t)))
      constructor
      · rw [Nat.pow_succ]
        have := Nat.mul_le_mul_left C (show a i + g ≤ 2*((2*C)^i*g) by omega)
        grind
      · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*C by omega)
        rw [Nat.mul_succ, Nat.pow_add]
        have e := Nat.mul_le_mul_left (2^(t*i)) (Nat.le_trans (Nat.mul_le_mul_right _ q) sb)
        have f := Nat.mul_le_mul_left C (show 2^(t*i)*b i + 2^(t*i)*(b 0 / 2^(t*t)) ≤ 2*b 0 by omega)
        grind
  exact aux t (Nat.le_refl t)

end LinearMatroid.PriceRounds
