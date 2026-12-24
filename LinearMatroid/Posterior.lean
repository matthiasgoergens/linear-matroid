import LinearMatroid.Freeze

/-! Rational identities for the distributional reduction.
The branching tree below is the tree of experiments, not the individual
comparisons inside each experiment. Values are conditional expectations. -/
namespace LinearMatroid.Posterior

def var (p : Rat) := p * (1-p)

theorem bounded (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) :
    0 ≤ var p ∧ 4 * var p ≤ 1 := by
  unfold var
  have h := Rat.mul_nonneg lo (show 0 ≤ 1-p by grind)
  have sq : 0 ≤ (2*p-1)*(2*p-1) := by
    by_cases hp : 0 ≤ 2*p-1
    · exact Rat.mul_nonneg hp hp
    · have h : 0 ≤ 1-2*p := by grind
      have := Rat.mul_nonneg h h
      grind
  grind

/-- Weighted identity to sum over all outcomes of one experiment.
The last term cancels by the posterior mean law. -/
theorem drift (w p q : Rat) :
    w * var q + w * ((q-p)*(q-p)) =
      w * var p + (1-2*p)*(w*q-w*p) := by
  unfold var
  grind

/-- Any proposed correction v earns at most the squared movement.
No need to compute or report the posterior in a progress witness. -/
theorem score (p q v : Rat) :
    2*v*(q-p) - v*v ≤ (q-p)*(q-p) := by
  by_cases h : 0 ≤ q-p-v
  · have := Rat.mul_nonneg h h
    grind
  · have h : 0 ≤ v+p-q := by grind
    have := Rat.mul_nonneg h h
    grind

/--
Predicting the r largest marginals beats an independent posterior draw,
whose expected number of missed winners equals the sum of variances. -/
theorem draw (p : Rat) : p - p*p = var p := by unfold var; grind

/- Stop with uncertainty at most cap, or run an experiment whose
expected drop pays for its cost. The two constructors for a forest
allow a finite sum over any number of conditional children. -/
mutual
inductive Plan (rate cap : Rat) : Rat → Rat → Rat → Type
  | stop (u : Rat) (small : u ≤ cap) (pos : 0 ≤ u) : Plan rate cap u 0 u
  | step (u price child work loss : Rat)
      (paid : rate * price + child ≤ u)
      (sub : Forest rate cap 1 child work loss) :
      Plan rate cap u (price+work) loss

inductive Forest (rate cap : Rat) : Rat → Rat → Rat → Rat → Type
  | nil : Forest rate cap 0 0 0 0
  | cons (w u cost err mass child work loss : Rat)
      (pos : 0 ≤ w) (p : Plan rate cap u cost err)
      (tail : Forest rate cap mass child work loss) :
      Forest rate cap (w+mass) (w*u+child) (w*cost+work) (w*err+loss)
end

variable {rate cap : Rat}
mutual
theorem account {u cost err : Rat} (p : Plan rate cap u cost err) :
    rate * cost ≤ u ∧ err ≤ cap := by
  match p with
  | .stop _ _ _ => grind
  | .step _ _ _ _ _ _ sub =>
    obtain ⟨h,e⟩ := combine sub
    grind

theorem combine {mass u cost err : Rat} (p : Forest rate cap mass u cost err) :
    rate * cost ≤ u ∧ err ≤ mass * cap := by
  match p with
  | .nil => grind
  | .cons _ _ _ _ _ _ _ _ pos t ts =>
    obtain ⟨h,e⟩ := account t
    obtain ⟨a,b⟩ := combine ts
    have := Rat.mul_le_mul_of_nonneg_left h pos
    have := Rat.mul_le_mul_of_nonneg_left e pos
    grind
end

end LinearMatroid.Posterior

namespace LinearMatroid.Posterior
open Freeze

/-- Clamp a global greedy prefix L to the interval [C,D].
h(S) is rank(S) minus the number of greedy winners in S.
The modular counts and rank inequalities give the two input conditions
via submodularity. -/
theorem clamp {α : Type} (h : Mask α → Nat)
    (submod : ∀ A B, h (join A B) + h (fun x => A x ∧ B x) ≤ h A + h B)
    (C D L : Mask α) (tight : h L = 0) :
    h (join C (fun x => D x ∧ L x)) ≤ h C + h D := by
  have := submod D L
  have := submod C (fun x => D x ∧ L x)
  omega

theorem rankSubmod {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A B : Mask α) :
    M.r (join A B) + M.r (fun x => A x ∧ B x) ≤ M.r A + M.r B := by
  have h := dr M xs full (A := fun x => A x ∧ B x) (B := A)
    (fun _ p => p.1) B
  rw [show join (fun x => A x ∧ B x) B = B by
    funext x; simp [join]] at h
  omega

/-- u is the summed posterior shift on the selected local prefix.
A constant shift per label pays a constant score per comparison. -/
theorem prefixScore (u eps m : Rat) (pos : 0 ≤ eps) (gain : eps*m ≤ u) :
    eps*eps*m ≤ 2*eps*u - eps*eps*m := by
  have := Rat.mul_le_mul_of_nonneg_left gain pos
  grind

end LinearMatroid.Posterior
