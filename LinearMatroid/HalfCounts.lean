import Std

/-! Clipping an integral submodular forecast. The absolute error
is measured after doubling, so odd targets are permitted. -/
namespace LinearMatroid.HalfCounts

def dist (a b : Int) := max (a-b) (b-a)

/-- At the upper cap, the change in loss is at most the signed change
of the estimate. Summing this inequality pays for redistribution. -/
theorem upper (a b t cap : Int) (ht : t ≤ 2*cap)
    (lo : min a cap ≤ b) (hi : b ≤ cap) :
    dist (2*b) t - dist (2*a) t ≤ 2*(b-a) := by
  unfold dist
  omega

theorem lower (a b t : Int) (ht : 0 ≤ t)
    (lo : 0 ≤ b) (hi : b ≤ max a 0) :
    dist (2*b) t - dist (2*a) t ≤ 2*(a-b) := by
  unfold dist
  omega

/-- Upper truncation. The minimiser after adding x either contains
x, paying its old marginal at a subset, or pays the cap. -/
theorem upperStep (a b cap before after : Int)
    (diff : b = after-before)
    (tryOld : after ≤ before+cap)
    (opt : before+cap ≤ after ∨ before+a ≤ after) :
    min a cap ≤ b ∧ b ≤ cap := by omega

/-- Monotone closure. The minimiser before adding x may already
contain x. Otherwise it pays a marginal at a superset. -/
theorem lowerStep (a b before after : Int) (diff : b = after-before)
    (nested : before ≤ after)
    (opt : after ≤ before ∨ after ≤ before+a) :
    0 ≤ b ∧ b ≤ max a 0 := by omega

theorem halfSize (m v u : Nat) (dense : 32*m ≤ v)
    (ceilings : 2*u ≤ v+m) : 10000*u ≤ 73*73*v := by omega

/-- Expected total volume of the four repair children is at most
one sixty-fourth. The associated square-root potential costs 1/4. -/
theorem repair (v k u : Rat) (small : 65536*k ≤ v)
    (bill : 128*u ≤ v + 65536*k) : 64*u ≤ v := by grind

/-- A path of old, upper-capped, final and target marginals. -/
structure Step where
  orig : Int
  capped : Int
  finalVal : Int
  target : Int
  cap : Int
  targetLo : 0 ≤ target
  targetHi : target ≤ 2*cap
  cLo : min orig cap ≤ capped
  cHi : capped ≤ cap
  fLo : 0 ≤ finalVal
  fHi : finalVal ≤ max capped 0

def loss (f : Step → Int) (xs : List Step) : Int :=
  (xs.map fun s => dist (2*f s) s.target).sum

def total (f : Step → Int) (xs : List Step) : Int := (xs.map f).sum

open Step in
theorem path (xs : List Step)
    (c : total capped xs ≤ total orig xs)
    (f : total capped xs ≤ total finalVal xs) :
    loss finalVal xs ≤ loss capped xs ∧ loss capped xs ≤ loss orig xs := by
  suffices loss finalVal xs - loss capped xs ≤ 2*(total capped xs - total finalVal xs) ∧
      loss capped xs - loss orig xs ≤ 2*(total capped xs - total orig xs) by omega
  clear c f
  induction xs with
  | nil => simp [loss,total]
  | cons s xs ih =>
    have a := upper _ _ _ _ s.targetHi s.cLo s.cHi
    have b := lower _ _ _ s.targetLo s.fLo s.fHi
    simp only [loss, total, List.map_cons, List.sum_cons] at ih ⊢
    omega

end LinearMatroid.HalfCounts
