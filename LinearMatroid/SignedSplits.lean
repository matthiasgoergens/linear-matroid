import LinearMatroid.SplitCredit

namespace LinearMatroid.SignedSplits

/-- A forced change flips the parity of the residual error, and a split
flips the answer and the split parity together. -/
def residual (root now parity : Bool) := (root ^^ now) ^^ parity

theorem move (root now parity bit : Bool) :
    residual root (now ^^ bit) (parity ^^ bit) = residual root now parity := by
  cases root <;> cases now <;> cases parity <;> cases bit <;> rfl

theorem guess (root now parity forecast : Bool) :
    (if root = (now ^^ forecast) then 0 else 1 : Nat) ≤
    (if parity = forecast then 0 else 1) +
    (if residual root now parity then 1 else 0) := by
  cases root <;> cases now <;> cases parity <;> cases forecast <;> decide

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Conditional square increment for one comparison. -/
theorem variance (p x u v : Rat) (fair : p*u + (1-p)*v = 0) :
    p*(x+u)*(x+u) + (1-p)*(x+v)*(x+v) =
      x*x + p*u*u + (1-p)*v*v := by
  have h := congrArg (fun y => x*y) fair
  grind

theorem stop (first last drift forced mart : Rat)
    (f : 0 ≤ first ∧ first ≤ 1) (l : 0 ≤ last ∧ last ≤ 1)
    (bound : -2 ≤ forced ∧ forced ≤ 2)
    (balance : last = first + drift + forced + mart) :
    mart*mart ≤ 18 + 2*drift*drift := by
  have := Rat.mul_nonneg (show 0 ≤ 3-(mart+drift) by grind)
    (show 0 ≤ 3+(mart+drift) by grind)
  have := sq (mart+2*drift)
  grind

/-- One label on a finite transcript tree. The arguments are its running
sum of comparison jumps, expected remaining squared jumps, expected
remaining segment count, and expected remaining squared split drifts.
A reset is allowed at any node satisfying the segment balance. -/
inductive Run : Rat → Rat → Rat → Rat → Prop where
  | done : Run 0 0 0 0
  | reset {x start finish a f v s b : Rat}
      (h : 0 ≤ start ∧ start ≤ 1) (k : 0 ≤ finish ∧ finish ≤ 1)
      (bound : -2 ≤ f ∧ f ≤ 2) (eq : finish = start + a + f + x)
      (next : Run 0 v s b) : Run x v (1+s) (a*a+b)
  | ask {x p u w v v' s s' b b' : Rat}
      (prob : 0 ≤ p ∧ p ≤ 1) (fair : p*u + (1-p)*w = 0)
      (left : Run (x+u) v s b) (right : Run (x+w) v' s' b') :
      Run x (p*(u*u+v)+(1-p)*(w*w+v')) (p*s+(1-p)*s') (p*b+(1-p)*b')

theorem tree {x v s b : Rat} (r : Run x v s b) :
    x*x + v ≤ 18*s + 2*b := by
  induction r with
  | done => grind
  | reset h k bound eq _ ih =>
    have := stop _ _ _ _ _ h k bound eq
    grind
  | @ask x p u w v v' s s' b b' prob fair _ _ il ir =>
    have l := Rat.mul_le_mul_of_nonneg_left il prob.1
    have h := Rat.mul_le_mul_of_nonneg_left ir (show 0 ≤ 1-p by grind)
    have := variance p x u w fair
    grind

theorem budget (n seg movement energy drop cost err parity : Rat)
    (counts : seg ≤ n+2*err)
    (stopping : movement ≤ 18*seg+2*energy)
    (forced : drop ≤ movement + 2*err)
    (paid : 2*cost + 4*err ≤ 8*n/100 + drop/1000)
    (energyBound : energy ≤ n) (parityBound : parity ≤ 12*n/100)
    (nn : 0 ≤ cost ∧ 0 ≤ err ∧ 0 ≤ n) :
    cost ≤ n/20 ∧ parity + 2*err + cost/2 ≤ 171*n/1000 := by grind

end LinearMatroid.SignedSplits
