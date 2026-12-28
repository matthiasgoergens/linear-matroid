import LinearMatroid.SharedSample

/-! A pointwise tail for the hidden miss count, in units set by the shared
sampling probability. All probabilities are finite rational averages. -/
namespace LinearMatroid.MenuScreen
open SharedSample LocalOrder LocalList Classical
noncomputable section
variable {α : Type}

theorem addPow (x : Rat) (m n : Nat) : x^(m+n) = x^m * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x n]; grind

theorem decay (x : Rat) (l : 0 ≤ x) (r : x ≤ 1) (m : Nat) :
    x^m * (1 + (m : Rat) * (1-x)) ≤ 1 := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    rw [Rat.pow_succ]
    have a : 0 ≤ (1-x)*(1-x) := Rat.mul_nonneg (by grind) (by grind)
    have b := Rat.mul_nonneg (show 0 ≤ (m : Rat) + 1 by
      have := Rat.natCast_nonneg (a := m); grind) a
    have c := Rat.mul_nonneg (Rat.pow_nonneg (n := m) l) b
    grind

theorem block (x : Rat) (l : 0 ≤ x) (r : x ≤ 1) (m : Nat)
    (scale : 1 ≤ (m : Rat) * (1-x)) (a : Nat) : x^(m*a) ≤ (1/2 : Rat)^a := by
  have i := decay x l r m
  have j := Rat.mul_le_mul_of_nonneg_left scale (Rat.pow_nonneg (n := m) l)
  have h : x^m ≤ 1/2 := by grind
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,addPow,Rat.pow_succ]
    have b := Rat.mul_le_mul_of_nonneg_right ih (Rat.pow_nonneg (n := m) l)
    have c := Rat.mul_le_mul_of_nonneg_left h
      (Rat.pow_nonneg (n := a) (show (0 : Rat) ≤ 1/2 by grind))
    exact Rat.le_trans b c

theorem down (x : Rat) (l : 0 ≤ x) (r : x ≤ 1) {a b : Nat} (e : a ≤ b) :
    x^b ≤ x^a := by
  induction e with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left r (Rat.pow_nonneg (n := n) l)
    grind

theorem scaleAvg (p c : Rat) (xs : List α) (f : Mask α → Rat) :
    avg p xs (fun S => c * f S) = c * avg p xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x t ih =>
    rw [avg,avg,ih,ih (fun S => f (add x S))]
    grind

theorem screen (M : Rank α) (B : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (basis : ∀ J, M.r (frozen B J) + sizeOfMask (fun y => B y ∧ J y) xs =
      M.r allItems)
    (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (m h t : Nat)
    (scale : 2 ≤ (m : Rat) * p * p)
    (large : m * (h+t) ≤ tally (fun x u => B x ∧ ¬takeItem M allItems x u) xs) :
    avg p xs (fun J => avg p xs (fun K =>
      if penalty M B (sample B J K) xs ≤ t then (1 : Rat) else 0)) ≤ (1/2 : Rat)^h := by
  let z : Rat := 1/2
  let x := 1-p*p+p*p*z
  have a := Rat.mul_nonneg lo lo
  have c := Rat.mul_le_mul_of_nonneg_left hi lo
  have l : 0 ≤ x := by unfold x z; grind
  have r : x ≤ 1 := by unfold x z; grind
  have e := block x l r m (by unfold x z; grind) (h+t)
  have w := Rat.le_trans (laplace M B xs full nd basis p z lo hi (by unfold z; grind) (by unfold z; grind))
    (Rat.le_trans (down x l r large) e)
  rw [addPow] at w
  have bound (j : Nat) : z^t * (if j ≤ t then (1 : Rat) else 0) ≤ z^j := by
    split
    · rw [Rat.mul_one]
      exact down z (by unfold z; grind) (by unfold z; grind) (by assumption)
    · rw [Rat.mul_zero]
      exact Rat.pow_nonneg (by unfold z; grind)
  have u := monotone p lo hi xs _ _ (fun J => monotone p lo hi xs _ _
    (fun K => bound (penalty M B (sample B J K) xs)))
  simp only [scaleAvg] at u
  have y := Rat.le_trans u w
  have pos : 0 < z^t := by
    clear large e w bound u y
    induction t with
    | zero => simp; grind
    | succ t ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by unfold z; grind)
  exact Rat.le_of_mul_le_mul_left (by rw [Rat.mul_comm (z^t) ((1/2 : Rat)^h)]; exact y) pos

end
end LinearMatroid.MenuScreen
