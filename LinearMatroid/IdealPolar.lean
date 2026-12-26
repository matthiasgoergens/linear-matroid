import Std

/-! Uncross independent draws by intersection and union.
Rational envelopes avoid any assumption about square roots. -/
namespace LinearMatroid.IdealPolar

def v (p : Rat) := p*(1-p)
def factor (p : Rat) := 7*(1+4*p)/24

private theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem tangent (p : Rat) : p*(1+p) ≤ factor p * factor p := by
  have := sq (1-2*p)
  have := sq (1+4*p)
  unfold factor
  grind

theorem step {p t : Rat} (a : 0 ≤ p) (b : p ≤ 1) (c : 0 ≤ t)
    (e : v p ≤ t*t) :
    0 ≤ p*p ∧ p*p ≤ 1 ∧ 0 ≤ t * factor p ∧
    v (p*p) ≤ (t * factor p)*(t * factor p) := by
  have lo := sq p
  have hi := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 1+p by grind)
  have pos := Rat.mul_nonneg c (show 0 ≤ factor p by unfold factor; grind)
  have l := Rat.mul_le_mul_of_nonneg_left (tangent p)
    (show 0 ≤ v p from Rat.mul_nonneg a (by grind))
  have h := Rat.mul_le_mul_of_nonneg_right e (sq (factor p))
  unfold v at *
  grind

theorem flip (p : Rat) : v (1-p) = v p := by unfold v; grind

theorem average (p t : Rat) :
    (t*factor p + t*factor (1-p))/2 = (7/8)*t := by unfold factor; grind

theorem minority {p t : Rat} (c : 0 ≤ t) (e : v p ≤ t*t) :
    p ≤ t ∨ 1-p ≤ t := by
  by_cases h : p ≤ t
  · exact .inl h
  by_cases k : 1-p ≤ t
  · exact .inr k
  have := Rat.mul_pos (show 0 < p-t by grind) (show 0 < 1-p-t by grind)
  have := Rat.mul_nonneg c (show 0 ≤ 1-2*t by grind)
  unfold v at *
  grind

def residual : Nat → Rat → Rat
  | 0, p => min p (1-p)
  | d+1, p => (residual d (p*p) + residual d (1-(1-p)*(1-p)))/2

theorem decay (d : Nat) (p t : Rat) (a : 0 ≤ p) (b : p ≤ 1) (c : 0 ≤ t)
    (e : v p ≤ t*t) : residual d p ≤ (7/8 : Rat)^d*t := by
  induction d generalizing p t with
  | zero =>
    rw [residual,Rat.pow_zero,Rat.one_mul]
    have := minority c e
    grind
  | succ d ih =>
    obtain ⟨l,h,u,w⟩ := step a b c e
    obtain ⟨l',h',u',w'⟩ := step (p := 1-p) (by grind) (by grind) c (by rwa [flip])
    have i := ih _ _ l h u w
    have j := ih (1-(1-p)*(1-p)) _ (by grind) (by grind) u' (by rwa [flip])
    have := congrArg (fun z => (7/8 : Rat)^d*z) (average p t)
    rw [residual,Rat.pow_succ]
    grind

theorem uniform (d : Nat) (p : Rat) (a : 0 ≤ p) (b : p ≤ 1) :
    residual d p ≤ (7/8 : Rat)^d*(1/2) := by
  apply decay d p _ a b (by grind)
  have := sq (1-2*p)
  unfold v
  grind

end LinearMatroid.IdealPolar

namespace LinearMatroid.IdealPolar

/-- The children are the intersection and union distributions. The same
reference basis is used at both children. Scores are expected deficits. -/
inductive Certificate (k : Rat) : Nat → Rat → Rat → Prop
| terminal {loss residual : Rat} (base : loss ≤ residual) :
    Certificate k 0 loss residual
| fork {d : Nat} {loss a b u v : Rat} (charge : 2*loss ≤ k+a+b)
    (left : Certificate k d a u) (right : Certificate k d b v) :
    Certificate k (d+1) loss ((u+v)/2)

theorem account {d : Nat} {k loss rest : Rat} (h : Certificate k d loss rest) :
    loss ≤ d*k/2 + rest := by
  induction h with
  | terminal base => simp; grind
  | fork charge left right ih jh =>
    grind

/-- An ideal has one unrestricted bit at the root. Its other bit
selects the side on which the ideal recurses. -/
inductive Cut : Nat → Type
| nil : Cut 0
| left {d} (x : Bool) (u : Cut d) : Cut (d+1)
| right {d} (x : Bool) (u : Cut d) : Cut (d+1)

def conflict : {d : Nat} → Cut d → Cut d → Nat
  | _, .nil, .nil => 0
  | _, .left _ u, .left _ v => conflict u v
  | _, .right _ u, .right _ v => conflict u v
  | _, .left x _, .right y _ => (x && !y).toNat
  | _, .right x _, .left y _ => (y && !x).toNat

theorem atMostOne {d} (u v : Cut d) : conflict u v ≤ 1 := by
  induction u with
  | nil => cases v; decide
  | left x u ih =>
    cases v with
    | left y v => exact ih v
    | right y v => cases x <;> cases y <;> simp [conflict]
  | right x u ih =>
    cases v with
    | right y v => exact ih v
    | left y v => cases x <;> cases y <;> simp [conflict]

/-- A basis picks one of x,y at each pair. True denotes x. -/
inductive Picks : Nat → Type
| nil : Picks 0
| node {d} (x : Bool) (l r : Picks d) : Picks (d+1)

def sumMiss : {d : Nat} → Picks d → Nat
  | _, .nil => 0
  | d+1, .node x l r =>
    (if x then 0 else 2^d) + sumMiss l + (if x then 2^d else 0) + sumMiss r

theorem meanMiss {d} (b : Picks d) : 2 * sumMiss b = d * 2^d := by
  induction b with
  | nil => rfl
  | @node d x l r ih jh =>
    rw [sumMiss,Nat.succ_mul d,Nat.pow_succ,← Nat.mul_assoc d]
    cases x <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
end LinearMatroid.IdealPolar

namespace LinearMatroid.IdealPolar

/-- Areas are unnormalised sums over orders, with multiplicities.
Subtracting the cost of the true answer cancels out in the gain. -/
theorem saving (prior actual left right optimumL optimumR : Int)
    (split : prior = left + right) (bestL : optimumL ≤ left) (bestR : optimumR ≤ right) :
    (prior - actual) - (optimumL + optimumR - actual) =
      (left - optimumL) + (right - optimumR) ∧
    0 ≤ prior - (optimumL + optimumR) := by omega

/-- Against two optimal branch bases the best pre-query choice
loses no more than either cost of guessing the wrong branch. -/
theorem bracket (prior ll lr rl rr : Int)
    (preL : prior ≤ ll + lr) (preR : prior ≤ rl + rr)
    (post : ll + rr ≤ prior) :
    0 ≤ prior - (ll + rr) ∧ prior - (ll + rr) ≤ min (lr - rr) (rl - ll) := by omega

/-- Across posterior leaves the unnormalised gains telescope. -/
inductive Budget : Nat → Nat → Nat → Prop
| stop (a : Nat) : Budget a a 0
| ask {a b c u v i j : Nat} (split : b+c ≤ a)
    (left : Budget b u i) (right : Budget c v j) :
    Budget a (u+v) (a-(b+c)+i+j)

theorem telescope {a b g : Nat} (t : Budget a b g) : a = b + g := by
  induction t with
  | stop => omega
  | ask h _ _ ih jh => omega

end LinearMatroid.IdealPolar
