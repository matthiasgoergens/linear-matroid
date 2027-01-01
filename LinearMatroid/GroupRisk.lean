import Std

/-! Priced squared loss on independent copies. At a terminal transcript
the variance of a sum is additive. One query changes a single coordinate. -/
namespace LinearMatroid.GroupRisk
variable {S : Type}

def total (f : S → Rat) : List S → Rat
  | [] => 0
  | x :: xs => f x + total f xs

theorem append (f : S → Rat) (xs ys : List S) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append,total,ih,Rat.add_assoc]

theorem mono (f g : S → Rat) (le : ∀ x, f x ≤ g x) (xs : List S) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => rw [total,total]; have := le x; grind

variable (loss : S → Rat) (split : S → S → S → Rat → Prop) (price : Rat)

inductive Pays : List S → Rat → Prop
  | stop (xs) : Pays xs (total loss xs)
  | ask (l r : List S) {x y z : S} {p a b : Rat} :
      split x y z p → 0 ≤ p → p ≤ 1 →
      Pays (l ++ y :: r) a → Pays (l ++ z :: r) b →
      Pays (l ++ x :: r) (price + p*a + (1-p)*b)

theorem interleave (V : S → Rat) (stop : ∀ x, V x ≤ loss x)
    (step : ∀ x y z p, split x y z p → V x ≤ price + p * V y + (1-p) * V z)
    {xs : List S} {cost : Rat} (tree : Pays loss split price xs cost) :
    total V xs ≤ cost := by
  induction tree with
  | stop xs => exact mono V loss stop xs
  | @ask l r x y z p a b s hp lp _ _ ha hb =>
    have h := Rat.mul_le_mul_of_nonneg_left ha hp
    have k := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-p by grind)
    simp only [append,total] at h k ⊢
    have := step x y z p s
    grind

/-- Every comparison saves exactly this much conditional squared loss.
Arbitrary contributions from the other copies cancel. -/
theorem gain (p a b c : Rat) :
    p*(a+c)*(a+c) + (1-p)*(b+c)*(b+c) -
      (p*a + (1-p)*b+c)*(p*a + (1-p)*b+c) = p*(1-p)*(a-b)*(a-b) := by
  grind

/-- Averaging uniformly random groups with common pair collision probability.
The global sum of errors is zero after centring. -/
theorem hash (diag off collision : Rat) (zero : diag + off = 0) :
    diag + collision * off = (1-collision)*diag := by
  rw [show off = -diag by grind]
  grind

theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- A non-singleton cell can lose at most one quarter per bit. -/
theorem cell (ps : List Rat) (v : Rat) (nn : 0 ≤ v)
    (single : ∀ p, ps = [p] → v = p*(1-p)) :
    total (fun p => p*(1-p)) ps ≤ v + (if ps.length ≤ 1 then 0 else (ps.length : Rat)/4) := by
  have bound (xs : List Rat) : total (fun p => p*(1-p)) xs ≤ (xs.length : Rat)/4 := by
    induction xs with
    | nil => simp [total]; grind
    | cons p xs ih =>
      have := square (p-1/2)
      simp only [total,List.length_cons,Rat.natCast_add]
      grind
  split
  · cases ps with
    | nil => simpa [total,Rat.add_zero] using nn
    | cons p ps =>
      cases ps with
      | nil => simp [total,single p rfl]
      | cons => simp_all
  · have := bound ps
    grind

end LinearMatroid.GroupRisk
