import LinearMatroid.ReleaseOverlap

/-! Two extra releases control two spectral levels of each monotone
release indicator. We omit the constant coefficient. -/
namespace LinearMatroid.PairEnergy

def moments (xs : List (Nat × Rat)) : Rat × Rat × Rat × Rat :=
  match xs with
  | [] => (0,0,0,0)
  | (k,w)::ys =>
    let (v,e,a,b) := moments ys
    (v+w, e+k*w, if k = 1 then a+w else a, if k = 2 then b+w else b)

theorem spectral (xs : List (Nat × Rat))
    (ok : ∀ x ∈ xs, 1 ≤ x.1 ∧ 0 ≤ x.2) :
    3*(moments xs).1 ≤ (moments xs).2.1 + 2*(moments xs).2.2.1 +
      (moments xs).2.2.2 := by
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
    split
    · subst k; grind
    have three : (3 : Rat) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have := Rat.mul_nonneg (show 0 ≤ (k : Rat) - 3 by grind) nn
    grind

/-- Adding an independent centred summand of variance v and fourth moment b. -/
theorem extend (a m v b h : Rat)
    (old : m ≤ 3*a*a + h*h*a) (next : b ≤ h*h*v) :
    m + 6*a*v + b ≤ 3*(a+v)*(a+v) + h*h*(a+v) := by
  have := Posterior.score 0 v 0
  grind

/-- u = first-level energy of a Boolean derivative divided by its mean d.
The input inequality is Hölder after dividing out the positive factors. -/
theorem derivative (u d h : Rat)
    (u0 : 0 ≤ u) (h0 : 0 ≤ h) (h1 : h ≤ 1) (dh : d ≤ h)
    (hold : u*u*u ≤ 3*d*u+h*h) : u*u ≤ 4*h := by
  by_cases small : u ≤ h
  · have := Rat.mul_nonneg (show 0 ≤ h-u by grind) (show 0 ≤ h+u by grind)
    have := Rat.mul_nonneg h0 (show 0 ≤ 1-h by grind)
    grind
  apply Classical.byContradiction; intro bad
  have := Rat.mul_nonneg (show 0 ≤ u-h by grind) h0
  have := Rat.mul_nonneg (show 0 ≤ h-d by grind) u0
  have := Rat.mul_pos (show 0 < u*u-4*h by grind) (show 0 < u by grind)
  grind

/-- t can be any rational upper bound on sqrt(h). -/
theorem absorb (mu e h t : Rat) (m0 : 0 ≤ mu) (mh : mu ≤ h)
    (t0 : 0 ≤ t) (ht : h ≤ t*t) (e0 : 0 ≤ e)
    (energy : 3*mu*(1-mu) ≤ (1+2*h+t)*e) : 3*mu ≤ e + 4*t*mu := by
  have lift := Rat.mul_nonneg (show 0 ≤ t*t-h by grind) e0
  have gap := Rat.mul_nonneg (show 0 ≤ t*t-mu by grind) m0
  have sq := Posterior.score 0 (16*t-5) 0
  have poly : 0 ≤ 1-5*t+8*t*t := by grind
  have bonus := Rat.mul_nonneg poly (Rat.mul_nonneg t0 m0)
  apply Classical.byContradiction; intro bad
  have := Rat.mul_pos (show 0 < 3*mu-e-4*t*mu by grind)
    (show 0 < 1+2*t*t+t by grind)
  grind


/-- The release indicator at both forced-on coordinates dominates
the mixed difference pointwise. -/
theorem mixed (a b c d : Nat) (ac : a ≤ c)
    (bd : b ≤ d) (cd : c ≤ d) :
    (a+d : Int) - b - c ≤ d ∧ -(d : Int) ≤ (a+d : Int) - b - c := by omega

/-- Each coefficient of size two occurs in two derivative sums. -/
theorem combine (mu a b e h t : Rat) (m0 : 0 ≤ mu) (mh : mu ≤ h)
    (t0 : 0 ≤ t) (ht : h ≤ t*t) (e0 : 0 ≤ e)
    (spec : 3*mu*(1-mu) ≤ e+2*a+b) (one : a ≤ h*e)
    (two : 2*b ≤ 2*t*e) : 3*mu ≤ e + 4*t*mu := by
  apply absorb mu e h t m0 mh t0 ht e0
  grind

/-- Summed spectral bound on labels of hit probability at most 1/64. -/
theorem diffuse (mass energy r : Rat)
    (localBound : 3*mass ≤ energy + 4*(1/8)*mass)
    (total : energy ≤ r) : 5*mass ≤ 2*r := by grind

/-- Sum the pointwise Young bounds with parameter 8L.
r is the mean released rank, i the mean overlap and w the mean coverage. -/
theorem overlap (r i w l : Rat) (l1 : 1 ≤ l) (small : 16*l*i ≤ r)
    (bound : 2*l*r ≤ 16*l*l*i + w/4) : 4*l*r ≤ w := by
  have := Rat.mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ r-16*l*i by grind)
  grind

/-- Any one of n+1 independent trials could be the unique hit. -/
theorem uniqueHit (h : Rat) (lo : 0 ≤ h) (hi : h ≤ 1) (n : Nat) :
    ((n : Rat)+1)*h*(1-h)^n + (1-h)^(n+1) ≤ 1 := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have nn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    have pow : 0 ≤ (1-h)^n := Rat.pow_nonneg (by grind)
    have loss := Rat.mul_nonneg (Rat.mul_nonneg
      (show 0 ≤ (n : Rat)+1 by grind) (Rat.mul_nonneg lo lo)) pow
    simp only [Rat.pow_succ,Rat.natCast_add] at *
    grind

theorem reuse (r miss : Rat)
    (average : 3*miss ≤ r + 4*(1/20)*r) : 5*miss ≤ 2*r := by grind

end LinearMatroid.PairEnergy
