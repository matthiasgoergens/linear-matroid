import LinearMatroid.LatticeRounds
import LinearMatroid.ShiftPairs

/-! Round elimination for the translated copies. Quantities used as
expectations in the counting lemmas have common denominators cleared. -/
namespace LinearMatroid.TranslationLift
variable {α β : Type}

/-- Graph reduction in characteristic two. The first coordinate stores
the target and the second the child. -/
theorem graph (sum : β → β → β) (zero : β)
    (cancel : ∀ x y, sum x y = zero ↔ x = y) (f : α → β) (x : α) (y : β) :
    sum (f x) y = zero ↔ y = f x := by rw [cancel, eq_comm]

/-- Two target addresses can share a translated copy at most once.
The difference law is cancellation of a nonzero field multiplier. -/
theorem unique {I G : Type} (move : I → G → G → G)
    (inj : ∀ i t a b, move i t a = move i t b → a = b)
    (diff : ∀ i j t u a b, i ≠ j → move i t a = move j t b →
      move i u a = move j u b → t = u)
    (i j : I) (t u a b : G) (ne : (i,a) ≠ (j,b))
    (h : move i t a = move j t b) (g : move i u a = move j u b) : t = u := by
  by_cases same : i = j
  · subst j
    exact False.elim (ne (congrArg (fun x => (i,x)) (inj _ _ _ _ h)))
  exact diff i j t u a b same h g

/-- A clean child survives among the p middle children on average unless
the first batch already has quadratic cost in p. -/
theorem eliminate (p q price childCost errors children loss scale : Nat)
    (expose : scale * p * p ≤ p * children + 192*q)
    (lower : childCost * children ≤ loss + price * errors)
    (rate : 192 * childCost ≤ p) :
    scale * p * childCost ≤ q + loss + price * errors := by
  by_cases zero : p = 0
  · simp [zero]
  apply Nat.le_of_mul_le_mul_right _ (show p > 0 by omega)
  have a := Nat.mul_le_mul_right childCost expose
  have b := Nat.mul_le_mul_right q rate
  have c := Nat.mul_le_mul_right p lower
  rw [Nat.add_mul, Nat.mul_right_comm (scale*p) p,
    Nat.mul_comm p children, Nat.mul_right_comm children p, Nat.mul_comm children childCost,
    Nat.mul_right_comm 192 q] at a
  rw [Nat.mul_comm p q] at b
  rw [Nat.add_mul, Nat.add_mul]
  rw [Nat.add_mul] at c
  omega

/-- Normalised accounting for one multiset quota. At each slope the
exposure probability times W² is bounded by a constant times
k W times a collision factor, plus the off-diagonal second moment.
Scale exposure and factors by the same denominator D. -/
theorem quota (slopes : List α) (exposed factor cross : α → Nat)
    (C k W D : Nat) (pos : 0 < W) (kp : 0 < k)
    (localBound : ∀ t ∈ slopes, exposed t * W * W ≤
        C * k * W * factor t + C * D * cross t)
    (budget : (slopes.map factor).sum ≤ 3*D*W)
    (second : (slopes.map cross).sum ≤ W*W) :
    (slopes.map exposed).sum ≤ 4*C*k*D := by
  have total (ts : List α) (sub : ∀ t ∈ ts, t ∈ slopes) :
      (ts.map exposed).sum * W * W ≤ C*k*W*(ts.map factor).sum +
        C*D*(ts.map cross).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := localBound t (sub t (by simp))
      specialize ih (fun x h => sub x (by simp [h]))
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
      omega
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_of_mul_le_mul_right _ pos
  have a := Nat.mul_le_mul_left (C*k*W) budget
  have b := Nat.mul_le_mul_left (C*D) second
  have d := Nat.mul_le_mul_right (W*W) (Nat.le_mul_of_pos_right (C*D) kp)
  have e : C*k*W*(3*D*W) + C*D*k*(W*W) = 4*C*k*D*W*W := by grind
  have := total slopes (fun _ h => h)
  omega

end LinearMatroid.TranslationLift
