import Std

/-! Concentration in a window for a sum of independent signed steps.
The auxiliary statistic is the covariance with the unweighted walk. -/
namespace LinearMatroid.ScoreWindow

def avg : List Rat → (Rat → Rat) → Rat → Rat
  | [], f, z => f z
  | a::xs, f, z => (avg xs f (z+a) + avg xs f (z-a))/2

def cov : List Rat → (Rat → Rat) → Rat → Rat
  | [], _, _ => 0
  | a::xs, f, z => (cov xs f (z+a) + cov xs f (z-a))/2 +
                    (avg xs f (z+a) - avg xs f (z-a))/2

private theorem combine (k B u v p q : Rat) (hk : 0 < k)
    (l : p*p ≤ k*(B*B-u*u)) (r : q*q ≤ k*(B*B-v*v)) :
    ((p+q)/2+(u-v)/2)*((p+q)/2+(u-v)/2) ≤ (k+1)*(B*B-((u+v)/2)*((u+v)/2)) := by
  have sq (x : Rat) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
      grind
  have := sq (p-q)
  have mid : ((p+q)/2)*((p+q)/2) ≤ k*(B*B-(u*u+v*v)/2) := by grind
  have extra := sq ((p+q)/2-k*((u-v)/2))
  have h := Rat.mul_le_mul_of_nonneg_left mid (show 0 ≤ k+1 by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < k by grind)
  grind

theorem upper (xs : List Rat) (f : Rat → Rat) (z B : Rat)
    (bound : ∀ x, f x * f x ≤ B*B) :
    cov xs f z * cov xs f z ≤ (xs.length + 1 : Rat)*(B*B - avg xs f z * avg xs f z) := by
  induction xs generalizing z with
  | nil =>
    have := bound z
    simp [avg,cov]
    grind
  | cons a xs ih =>
    simp only [List.length_cons,Rat.natCast_add,cov,avg]
    exact combine _ _ _ _ _ _ (by have : (0 : Rat) ≤ xs.length := Rat.natCast_nonneg; grind)
      (ih (z+a)) (ih (z-a))

private theorem step (xs : List Rat) (f hit : Rat → Rat) (a z : Rat)
    (h : ∀ x, hit (x+a) + hit (x-a) ≤ f (x+a) - f (x-a)) :
    avg xs hit (z+a) + avg xs hit (z-a) ≤ avg xs f (z+a) - avg xs f (z-a) := by
  induction xs generalizing z with
  | nil => exact h z
  | cons b xs ih =>
    simp only [avg]
    have := ih (z+b)
    have := ih (z-b)
    grind

theorem lower (xs : List Rat) (f hit : Rat → Rat) (z : Rat)
    (h : ∀ a ∈ xs, ∀ x, hit (x+a) + hit (x-a) ≤ f (x+a) - f (x-a)) :
    (xs.length : Rat) * avg xs hit z ≤ cov xs f z := by
  induction xs generalizing z with
  | nil => simp [cov]
  | cons a xs ih =>
    specialize ih (h := fun b hb => h b (by simp [hb]))
    have := ih (z+a)
    have := ih (z-a)
    have := step xs f hit a z (h a (by simp))
    simp only [List.length_cons,Rat.natCast_add,cov,avg]
    grind

def clip (B x : Rat) := if x < -B then -B else if B < x then B else x
def inside (w x : Rat) : Rat := if -w ≤ x ∧ x ≤ w then 1 else 0

theorem window (xs : List Rat) (z w : Rat) (hw : 0 ≤ w)
    (steps : ∀ a ∈ xs, 1 ≤ a) :
    let p := avg xs (inside w) z
    let n := (xs.length : Rat)
    (n*p)*(n*p) ≤ (n+1)*((w+1)*(w+1)) := by
  have h := lower xs (clip (w+1)) (inside w) z (by
    intro a ha x
    have := steps a ha
    unfold clip inside
    grind)
  have u := upper xs (clip (w+1)) z (w+1) (by
    intro x
    have : - (w+1) ≤ clip (w+1) x ∧ clip (w+1) x ≤ w+1 := by unfold clip; grind
    have := Rat.mul_nonneg (show 0 ≤ (w+1) - clip (w+1) x by grind)
      (show 0 ≤ (w+1) + clip (w+1) x by grind)
    grind)
  have nn (ys : List Rat) (x : Rat) : 0 ≤ avg ys (inside w) x := by
    induction ys generalizing x with
    | nil => simp only [avg,inside]; split <;> decide
    | cons a ys ih =>
      have := ih (x+a)
      have := ih (x-a)
      rw [avg]
      grind
  have pos := Rat.mul_nonneg (Rat.natCast_nonneg (a := xs.length)) (nn xs z)
  have mono := Rat.mul_le_mul_of_nonneg_left h pos
  have mono' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans pos h)
  have sq (x : Rat) : 0 ≤ x*x := by
    by_cases t : 0 ≤ x
    · exact Rat.mul_nonneg t t
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
      grind
  have := Rat.mul_nonneg (show 0 ≤ (xs.length : Rat)+1 by
      have := Rat.natCast_nonneg (a := xs.length); grind) (sq (avg xs (clip (w+1)) z))
  dsimp only
  grind

end LinearMatroid.ScoreWindow
