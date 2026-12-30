import Std

/-! Synchronised prefix sweeps for half reservations, and propagation
of a phase along a path of candidate neighbours. -/
namespace LinearMatroid.ColourPairs

/-- For each step, charge fresh labels their original witness mass
plus the positive part of the change on these labels. A marked split
of a pivotal pair saves one unit in doubled rank. -/
inductive Sweep : Nat → Nat → Nat → Nat → Prop
  | nil : Sweep 0 0 0 0
  | step {r z e b u w d s : Nat} : Sweep r z e b →
      2*u + s ≤ w+d → Sweep (r+u) (z+w) (e+d) (b+s)

theorem bill {r z e b : Nat} (s : Sweep r z e b) :
    2*r+b ≤ z+e := by
  induction s with
  | nil => decide
  | step _ _ ih => omega

theorem separated {r e b a f h : Nat}
    (left : Sweep r (2*r) e b) (right : Sweep r (2*r) a f)
    (le : e ≤ h) (la : a ≤ h) : b+f ≤ 2*h := by
  have := bill left
  have := bill right
  omega

/-- A local pair raises rank by one, either member alone already
suffices. A step seeing one endpoint gets no further rank. -/
theorem pairStep (seen prior gain : Nat) (size : seen ≤ 2)
    (one : seen > 0 → 1 ≤ prior) (inc : prior + gain ≤ 1) :
    2*gain + (if seen = 1 then 1 else 0) ≤ 2-seen := by
  split <;> omega

/-- Alternating bits with one known position have a unique phase. -/
theorem phase (u v : Nat → Bool) (n j : Nat) (hj : j < n)
    (agree : u j = v j)
    (hu : ∀ i, i+1 < n → u (i+1) = !(u i))
    (hv : ∀ i, i+1 < n → v (i+1) = !(v i)) :
    ∀ i, i < n → u i = v i := by
  have first : u 0 = v 0 := by
    induction j with
    | zero => exact agree
    | succ j ih =>
      apply ih (by omega)
      rw [hu j hj, hv j hj] at agree
      simpa using agree
  intro i hi
  induction i with
  | zero => exact first
  | succ i ih => rw [hu i hi, hv i hi, ih (by omega)]

end LinearMatroid.ColourPairs
