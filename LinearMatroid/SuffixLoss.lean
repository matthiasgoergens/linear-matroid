import LinearMatroid.GroupReplay
/-! A uniform bound for the largest deficit in a Bernoulli prefix.
The adversary chooses the prefix after seeing every bit. -/
namespace LinearMatroid.SuffixLoss

def step (p : Rat) (hit : Bool) (x : Rat) : Rat :=
  max 0 (x+p-(if hit then 2 else 0))

def peak (p : Rat) : List Bool → Rat
  | [] => 0
  | h::t => step p h (peak p t)

def mean (p : Rat) : Nat → (Rat → Rat) → Rat
  | 0, f => f 0
  | m+1, f => mean p m fun x => (1-p)*f (step p false x) + p*f (step p true x)

theorem loss (p : Rat) (u v : List Bool) :
    p * (u.length : Rat) ≤ peak p (u ++ v) + 2 * (u.count true : Rat) := by
  induction u with
  | nil =>
    have z : 0 ≤ peak p v := by cases v <;> simp [peak,step] <;> grind
    simp <;> grind
  | cons h u ih =>
    cases h <;> simp [peak,step,Rat.natCast_add] <;> grind

theorem extend (p : Rat) (hp : 0 ≤ p) (cap : p ≤ 1) (m : Nat)
    (f : Rat → Rat) (mono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y) :
    mean p m f ≤ mean p (m+1) f := by
  induction m generalizing f with
  | zero =>
    have a := Rat.mul_nonneg (show 0 ≤ 1-p by grind)
      (show 0 ≤ f (step p false 0) - f 0 by
        have := mono 0 (step p false 0) (by grind) (by unfold step; grind)
        grind)
    have b := Rat.mul_nonneg hp (show 0 ≤ f (step p true 0) - f 0 by
      have := mono 0 (step p true 0) (by grind) (by unfold step; grind)
      grind)
    simp only [mean]
    grind
  | succ m ih =>
    simp only [mean]
    apply ih
    intro x y _ le
    have diff (h : Bool) : 0 ≤ f (step p h y) - f (step p h x) := by
      have := mono (step p h x) (step p h y) (by unfold step; grind)
        (by unfold step; grind)
      grind
    have := Rat.mul_nonneg hp (diff true)
    have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (diff false)
    grind

theorem integrate (p : Rat) (hp : 0 ≤ p) (cap : p ≤ 1) (m : Nat)
    (f g r : Rat → Rat)
    (h : ∀ x, f x + 2*p*g x ≤ r x + 4*p) :
    mean p m f + 2*p*mean p m g ≤ mean p m r + 4*p := by
  induction m generalizing f g r with
  | zero => exact h 0
  | succ m ih =>
    rw [mean,mean,mean]
    apply ih
    intro x
    have diff (y : Rat) : 0 ≤ r y + 4*p - (f y + 2*p*g y) := by
      have := h y
      grind
    have := Rat.mul_nonneg hp (diff (step p true x))
    have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (diff (step p false x))
    grind

theorem bounded (p : Rat) (pos : 0 < p) (cap : p ≤ 1) (m : Nat) :
    mean p m (fun x => x) ≤ 2 := by
  have hp : 0 ≤ p := by grind
  have sq (x : Rat) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Rat.mul_nonneg h h
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind
  have a := extend p hp cap m (fun x => x*x) (by
    intro x y hx e
    have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)
    grind)
  rw [mean] at a
  have b := integrate p hp cap m
    (fun x => (1-p)*(step p false x * step p false x) + p*(step p true x * step p true x))
    (fun x => x) (fun x => x*x) (by
      intro x
      have cut (z : Rat) : 0 ≤ z*z - max 0 z * max 0 z := by
        have := sq z
        grind
      have := Rat.mul_nonneg hp (cut (x+p-2))
      have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (cut (x+p))
      have := sq p
      simp only [step, Bool.false_eq_true, ↓reduceIte]
      grind)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos pos (show 0 < mean p m (fun x => x) - 2 by grind)
  grind

/-- Absorb local solves into the score by penalising their volume. -/
theorem small (mass err w h v R bill rate : Rat) (pos : 0 ≤ R) (nn : 0 ≤ v)
    (cheap : 8*rate ≤ R) (witness : mass+140*h+v ≤ 4*w+140*err)
    (price : R*(w-35*h) ≤ 2*(bill + rate*v)) :
    R*mass ≤ 140*R*err + 8*bill := by
  have := Rat.mul_nonneg (show 0 ≤ R-8*rate by grind) nn
  have := Rat.mul_nonneg pos (show 0 ≤ 4*w+140*err-(mass+140*h+v) by grind)
  grind

end LinearMatroid.SuffixLoss
