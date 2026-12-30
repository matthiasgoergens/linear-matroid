import Std

/-! First successful threshold in a projected parallel class.
The potential is the fraction of still competitive words at a node. -/
namespace LinearMatroid.FirstHit

/-- Two independent uniform draws from the eligible words. The
diagonal cannot improve strictly, and at most one orientation wins. -/
theorem strictPairs (m : Nat) : m*(m-1) + m = m*m := by
  cases m with
  | zero => decide
  | succ k => simp [Nat.mul_succ, Nat.succ_mul]

/-- Normalised mass lost by breaking a record. A fraction p of
words improve. Conditional on two such draws, at most half of the
ordered pairs can improve twice. -/
theorem localDrop (p after both : Rat)
    (partition : after = (1-p)*p + both)
    (strict : 2*both ≤ p*p) : 2*after+p*p ≤ 2*p := by grind

/-- Track the mean mass before drawing, its second moment, and
the mean after drawing. New tests enter at the next level. -/
inductive Path : Rat → Rat → Rat → Nat → Prop where
  | stop (p : Rat) (pos : 0 ≤ p) : Path p 0 0 0
  | step (p sq after extra budget total : Rat) (n : Nat)
      (moment : p*p ≤ sq)
      (decay : 2*after + sq ≤ 2*p)
      (tail : Path (after+extra) budget total n) :
      Path p (extra+budget) (p+total) (n+1)

/-- A linearised Cauchy bound, for any positive tuning parameter. -/
theorem records {p budget total : Rat} {n : Nat}
    (path : Path p budget total n) (t : Rat) :
    2*t*total ≤ 2*(p+budget) + (n : Rat)*t*t := by
  induction path with
  | stop p pos => simp; grind
  | step p sq after extra budget total n moment decay tail ih =>
    have : 0 ≤ (p-t)*(p-t) := by
      by_cases h : 0 ≤ p-t
      · exact Rat.mul_nonneg h h
      have g : 0 ≤ t-p := by grind
      have := Rat.mul_nonneg g g
      grind
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

/-- A pointer inherited from the parent survives a uniform binary
descent with probability one half when previously valid. -/
theorem pointers (old hits newHits oldSum newSum changes : Rat)
    (bound : newHits ≤ old/2 + changes)
    (sum : newSum = oldSum + newHits)
    (prior : oldSum + old ≤ 2*hits) :
    newSum + newHits ≤ 2*(hits+changes) := by grind

/-- For a monotone digit schedule, a test assigned the true digit
succeeds on a witness. No earlier successful test can overshoot. -/
theorem digit {α : Type} (price band : α → Nat) (x w : α)
    (min : ∀ y, price w ≤ price y)
    (target : band w = price w) (hit : price x ≤ band x)
    (first : ∀ y, price y ≤ band y → band x ≤ band y) :
    band x = price w := by
  have := min x
  have := first w (by omega)
  omega

end LinearMatroid.FirstHit
