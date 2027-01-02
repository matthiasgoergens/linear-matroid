import Std

/-! Rational accounting for simultaneous private comparison tests.
An atom of a tester mixture has mass p, left score x and right score y.
No bound on a single score or per-order total score is required. -/
namespace LinearMatroid.PrivateSpectral

theorem square (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -a := by grind
  have := Rat.mul_nonneg n n
  grind

inductive Moments : Rat → Rat → Rat → Prop where
  | empty : Moments 0 0 0
  | step {a b c} (p x y : Rat) (hp : 0 ≤ p) : Moments a b c →
      Moments (p*x*x+a) (p*y*y+b) (p*x*y+c)

theorem form {a b c : Rat} (h : Moments a b c) (u v : Rat) :
    0 ≤ a*u*u + b*v*v - 2*c*u*v := by
  induction h with
  | empty => grind
  | step p x y hp _ ih =>
    have := Rat.mul_nonneg hp (square (x*u-y*v))
    grind

theorem cauchy {a b c : Rat} (h : Moments a b c) : c*c ≤ a*b := by
  have hb := form h 0 1
  by_cases pos : 0 < b
  · have le := form h b c
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  have e : b = 0 := by grind
  have f := form h c ((a+1)/2)
  subst b; grind

/-- Weighted Young inequality for the mixture payoff at a pair
of inputs and one test. -/
theorem localPay {a b c : Rat} (h : Moments a b c) (j t : Rat) :
    2*t*(j*c) ≤ t*t*(j*j) + a*b := by
  have := square (t*j-c)
  have := cauchy h
  grind

/-- At a leaf, b is the mean squared right score of the test.
Queried comparisons have zero reversal mask and cost nothing here. -/
inductive Leaf (delta : Rat) : Rat → Rat → Rat → Prop where
  | empty : Leaf delta 0 0 0
  | next {x y z} (j a b c : Rat) (pos : 0 ≤ a)
      (young : ∀ t : Rat, 2*t*c ≤ t*t*j + a*b)
      (light : a ≤ delta ∨ (j = 0 ∧ c = 0)) (right : 0 ≤ b) :
      Leaf delta x y z → Leaf delta (j+x) (b+y) (c+z)

theorem leafBound {delta x y z : Rat} (d : 0 ≤ delta) (h : Leaf delta x y z)
    (t : Rat) : 2*t*z ≤ t*t*x + delta*y := by
  induction h with
  | empty => grind
  | next j a b c _ young light right _ ih =>
    have := young t
    rcases light with le | eq
    · have := Rat.mul_le_mul_of_nonneg_right le right
      grind
    · have := Rat.mul_nonneg d right
      obtain ⟨rfl,rfl⟩ := eq; grind


/-- Average the two scores at a single test over all input pairs
in one leaf, before summing over tests. -/
theorem average (xs : List (Rat × Rat × Rat × Rat)) (t : Rat)
    (h : ∀ v ∈ xs, Moments v.1 v.2.1 v.2.2.1) :
    2*t*(xs.map (fun v => v.2.2.2*v.2.2.1)).sum ≤
    t*t*(xs.map (fun v => v.2.2.2*v.2.2.2)).sum +
    (xs.map (fun v => v.1*v.2.1)).sum := by
  induction xs with
  | nil => simp; grind
  | cons v xs ih =>
    have := localPay (h v (by simp)) v.2.2.2 t
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    grind

/-- The cross term factors because the two leaf draws are independent.
Here xs and ys list scaled marginal scores, one entry per draw. -/
theorem independent (xs ys : List Rat) :
    (xs.map (fun x => (ys.map (fun y => x*y)).sum)).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have aux : (ys.map (fun y => x*y)).sum = x*ys.sum := by
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih]; grind
    simp only [List.map_cons,List.sum_cons,aux,ih]
    grind

/-- Pay for the probes and residual score together. At an internal
node the probability mass reaching it times delta is paid from
the integrated left score of the newly asked test. -/
inductive Ledger (delta : Rat) : Rat → Rat → Rat → Rat → Rat → Prop where
  | stop {x y z : Rat} : Leaf delta x y z → Ledger delta 0 0 x y z
  | ask {l r a b c d e f g h : Rat} (mass price : Rat)
      (pay : mass * delta ≤ price) :
      Ledger delta l a b c d → Ledger delta r e f g h →
      Ledger delta (l+r+mass) (a+e+price) (b+f) (c+g) (d+h)

theorem ledger {delta q cost x y z : Rat} (d : 0 ≤ delta)
    (h : Ledger delta q cost x y z) (t : Rat) :
    q*delta ≤ cost ∧ 2*t*z ≤ t*t*x + delta*y := by
  induction h with
  | stop h =>
    have := leafBound d h t
    grind
  | ask _ _ _ _ _ _ _ => grind

end LinearMatroid.PrivateSpectral
