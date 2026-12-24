import LinearMatroid.Posterior

/-! The first level of a release indicator is bounded by the chance
of being nominated. The remaining levels cost at least two units
of energy per unit of variance. -/
namespace LinearMatroid.ReleaseOverlap
open Posterior

def moments (xs : List (Nat × Rat)) : Rat × Rat × Rat :=
  match xs with
  | [] => (0,0,0)
  | (k,w)::ys =>
    let (v,e,a) := moments ys
    (v+w, e+k*w, if k = 1 then a+w else a)

theorem spectral (xs : List (Nat × Rat))
    (ok : ∀ x ∈ xs, 1 ≤ x.1 ∧ 0 ≤ x.2) :
    2*(moments xs).1 ≤ (moments xs).2.1 + (moments xs).2.2 := by
  induction xs with
  | nil => simp [moments]; grind
  | cons x xs ih =>
    obtain ⟨k,w⟩ := x
    have ⟨pos,nn⟩ := ok (k,w) (by simp)
    change 1 ≤ k at pos
    change 0 ≤ w at nn
    have := ih (fun y hy => ok y (by simp [hy]))
    simp only [moments]
    split
    · subst k; grind
    · have two : (2 : Rat) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have := Rat.mul_nonneg (show 0 ≤ (k : Rat) - 2 by grind) nn
      grind

/-- Sum this over coordinates. d is the pivotal probability,
s the probability the row is absent, h the nomination probability. -/
theorem cap (s h d : Rat) (d0 : 0 ≤ d) (hit : s*d ≤ h) :
    s*(d*d) ≤ h*d := by
  have := Rat.mul_nonneg (show 0 ≤ h-s*d by grind) d0
  grind

theorem absorb (s h mu e a : Rat) (spect : 2*var mu ≤ e+a)
    (first : s*a ≤ h*e) (h0 : 0 ≤ h) (hs : h ≤ s)
    (e0 : 0 ≤ e) (v0 : 0 ≤ var mu) :
    2*s*var mu ≤ s*e + 2*h*mu := by
  have t := Rat.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ e+a-2*var mu by grind)
  have u := Rat.mul_nonneg (show 0 ≤ s-h by grind)
    (show 0 ≤ (s+h)*e-2*s*var mu by grind)
  have z := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) e0
  have m := Rat.mul_nonneg h0 (show 0 ≤ mu-var mu by
    unfold var at *
    by_cases pos : 0 ≤ mu
    · have := Rat.mul_nonneg pos pos; grind
    · have n : 0 ≤ -mu := by grind
      have := Rat.mul_nonneg n n; grind)
  by_cases pos : 0 < s
  · by_cases bad : 0 < 2*s*var mu - (s*e + 2*h*var mu)
    · have := Rat.mul_pos pos bad; grind
    · grind
  · have : s = 0 := by grind
    have : h = 0 := by grind
    grind

theorem young (l mu h : Rat) (lo : 0 ≤ h) (hi : h ≤ 1) :
    2*l*mu*h ≤ l*l*(mu*mu) + h := by
  have := Posterior.score 0 h (l*mu)
  have := Rat.mul_nonneg lo (show 0 ≤ 1-h by grind)
  grind

/-- Cleared form of the small-marginal bound. m is the expected
mass on labels of probability at most 1/(64*t), r the expected
projection rank, s=1-p and t one plus the number of filters. -/
theorem pool (s t r m w : Rat) (s0 : 1 ≤ 2*s) (s1 : s ≤ 1)
    (t1 : 1 ≤ t) (r0 : 0 ≤ r) (m0 : 0 ≤ m)
    (energy : 2*s*(64*t-1)*m ≤ 64*t*s*s*r + 2*w)
    (mass : 2*r ≤ 3*m) : 4*t*r ≤ w := by
  have ts := Rat.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ s by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg ts r0) (show 0 ≤ 1-s by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ t-1 by grind)
    (show 0 ≤ s by grind)) m0
  have := Rat.mul_nonneg ts (show 0 ≤ 3*m-2*r by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ t by grind) r0)
    (show 0 ≤ 2*s-1 by grind)
  have := Rat.mul_nonneg (show 0 ≤ t by grind) r0
  grind

end LinearMatroid.ReleaseOverlap
