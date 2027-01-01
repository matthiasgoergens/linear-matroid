import LinearMatroid.LatticePilot

/-! A correction can move either way. Its variation, rather than the
number of affected labels, bounds its contribution to the pilot error. -/
namespace LinearMatroid.PilotCorrection
open LatticePilot
variable {α : Type} (l : Cuts α)

def Controls (g p : α → Int) :=
  ∀ u w, l.le u w → max (g w - g u) (g u - g w) ≤ p w - p u

theorem layer {g p : α → Int} (control : Controls l g p)
    {u z w : α} (a : l.le u z) (b : l.le z w) :
    2 * (g u - g z) + g w - g u ≤ p w - p u := by
  have := control u z a
  have := control z w b
  omega

/-- Each bill uses its own interior point. No monotonicity of g needed. -/
theorem chain {g p : α → Int} (control : Controls l g p)
    (u z : Nat → α) (n : Nat)
    (inside : ∀ i, i < n → l.le (u i) (z i) ∧ l.le (z i) (u (i+1))) :
    2 * total (fun i => g (u i) - g (z i)) n + g (u n) - g (u 0) ≤
      p (u n) - p (u 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i hi => inside i (by omega))
    have := layer l control (inside n (by omega)).1 (inside n (by omega)).2
    rw [total]
    omega

theorem adjusted (q cap slack delta bad : Int) (hq : 1 ≤ q) (hc : q ≤ cap)
    (hs : 0 ≤ slack) (pay : (cap-1) * (bad-delta) ≤ slack) :
    (q-1) * (bad-delta) ≤ slack := by
  by_cases h : 0 ≤ bad - delta
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : q-1 ≤ cap-1) h) pay
  · have := Int.mul_le_mul_of_nonneg_left (by omega : bad-delta ≤ 0)
      (by omega : 0 ≤ q-1)
    simp only [Int.mul_zero] at this
    omega

theorem pair {g p : α → Int} (control : Controls l g p)
    {u z w y : α} (a : l.le u z) (b : l.le z w)
    (c : l.le u y) (d : l.le y w) :
    g z + g y - g u - g w ≤ p w - p u := by
  have := control u z a
  have := control z w b
  have := control u y c
  have := control y w d
  omega

/-- Two reversed pairs force a large variation budget even with exceptions. -/
theorem obstruction (r k t a b c d lo hi : Int)
    (first : a + b - lo - hi ≤ t) (second : c + d - lo - hi ≤ t)
    (required : 2 * (r-2) - k ≤ (a + b - lo - hi) + (c + d - lo - hi)) :
    2 * (r-2) ≤ k + 2*t := by omega

end LinearMatroid.PilotCorrection
