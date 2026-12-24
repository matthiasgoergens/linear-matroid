import LinearMatroid.Posterior

/-! Algebra for sequentially solving approximately correct blocks under
a prior maximising distributional comparisons per unit potential.
Rational identities only. Entropy and conditioning are external. -/
namespace LinearMatroid.HardSplits
open Posterior

def g (t : Rat) := 3*t - t*t

theorem tangent (x y : Rat) :
    g y + (y-x)*(y-x) = g x + (3-2*x)*(y-x) := by
  unfold g
  grind

/-- Weights can absorb both probability and size. -/
def mass (xs : List (Rat × Rat)) (f : Rat → Rat) : Rat :=
  (xs.map fun a => a.1 * f a.2).sum

theorem dispersion (xs : List (Rat × Rat)) (x : Rat) :
    mass xs g + mass xs (fun y => (y-x)*(y-x)) =
      mass xs (fun _ => g x) + (3-2*x) * mass xs (fun y => y-x) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have h := congrArg (fun z => a.1*z) (tangent x a.2)
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

/-- The linear part pays for entropy lost under conditioning. An
approximate answer may increase the total entropy by at most e. -/
theorem drift (x change e : Rat) (lo : 0 ≤ x) (hi : x ≤ 1)
    (lost : change ≤ e) (nn : 0 ≤ e) :
    (3-2*x)*change + (e-change) ≤ 3*e := by
  have := Rat.mul_nonneg (show 0 ≤ 2-2*x by grind) (show 0 ≤ e-change by grind)
  have := Rat.mul_nonneg lo nn
  grind

/-- One exact corner level at rate p with expected prediction error
at most p²n uses at most 4pn total expected child labels. -/
theorem repair (p k n m : Rat) (pos : 0 < p)
    (few : k ≤ p*p*n) (size : p*m ≤ 2*p*p*n + 2*k) :
    m ≤ 4*p*n := by
  apply Classical.byContradiction
  intro h
  have := Rat.mul_pos pos (show 0 < m-4*p*n by grind)
  grind

/-- Attaining the record price forces the sum of potential drops
and the normalised shortfall of the child costs to be small. -/
theorem record (parent child paid overhead spread loss slack : Rat)
    (simulate : parent ≤ overhead + paid)
    (potential : child + spread + loss ≤ parent + slack) :
    spread + loss + (child-paid) ≤ overhead + slack := by
  grind

/-- Solving a group first and then last. Both budgets approach the
same size-proportional target, so the information gap is small. -/
theorem information (first last target e f : Rat)
    (early : first ≤ target+e) (late : target ≤ last+f) :
    first-last ≤ e+f := by grind

open Freeze Classical
variable {α : Type}

def common : List (Mask α) → Mask α
  | [] => fun _ => True
  | a::xs => fun x => a x ∧ common xs x

/-- Each extra independent prefix can be intersected at additive
slack cost. The law of the masks is irrelevant for this step. -/
theorem intersection (f : Mask α → Rat)
    (sub : ∀ A B, f (fun x => A x ∧ B x) + f (join A B) ≤ f A + f B)
    (nn : ∀ A, 0 ≤ f A) (zero : f (fun _ => True) = 0)
    (xs : List (Mask α)) : f (common xs) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp [common,zero]
  | cons a xs ih =>
    have := sub a (common xs)
    have := nn (join a (common xs))
    simp only [common,List.map_cons,List.sum_cons]
    grind

/-- In a finite mixture, averaging a centred label statistic on
the whole intersection equals weighting labels by their probability
of inclusion. A common denominator can be applied afterwards. -/
theorem average (masks : List (Mask α)) (labels : List α) (v : α → Rat) :
    (masks.map fun A => (labels.map fun i => if A i then v i else 0).sum).sum =
    (labels.map fun i => v i * (masks.map fun A => if A i then (1 : Rat) else 0).sum).sum := by
  induction masks with
  | nil => induction labels <;> simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at * <;> grind
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction labels with
    | nil => simp; grind
    | cons i ys h =>
      simp only [List.map_cons,List.sum_cons] at *
      by_cases e : a i <;> simp only [e,ite_true,ite_false] <;> grind

end LinearMatroid.HardSplits
