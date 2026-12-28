import LinearMatroid.SignedSquare
import LinearMatroid.FilterChanges

/-! Replay one location conditional on its own ticket. Other flags may
depend on the location being redrawn. -/
namespace LinearMatroid.TicketReplay

def a : Rat := 257/1000
def b : Rat := 83/125
def t : Rat := 10537/83000
def alpha : Rat := 37761/83000
def beta : Rat := 921/257
def g : Rat := 407/257

theorem rates :
    0 < t ∧ t < a ∧ a < b ∧ b < 1 ∧ alpha = beta*t ∧
    (1+alpha-t)/a-beta = g ∧ (1+alpha-t)/b-beta = -g ∧
    g*a = b-a := by unfold a b t alpha beta g; grind

/-- Keep the original state if ticketed and otherwise draw from
the conditional law. The resulting mean is the conditional mean. -/
theorem redraw (joint conditionalMean : Rat)
    (mass : t*conditionalMean = joint) :
    joint+(1-t)*conditionalMean = conditionalMean := by grind

/-- With all other raw coins fixed, u and v are the edited potential
bits with the pilot bit respectively off and on. c counts survival
on a ticket (joint mass). The flag is fixed across the two cases. -/
theorem localBill (u v c : Rat) (mono : u ≤ v) (flag : Bool) :
    let i := if flag then b else a
    let w := (1-a)*u + a*v
    let y := (i-a)*u + a*v
    let ticketHit := (t/i)*y
    let z := y+c-ticketHit
    let paid := i+w+t-ticketHit
    paid+alpha*(c/t)-beta*z ≤ i+t+(if flag then -g else g)*y := by
  cases flag <;> simp only [Bool.false_eq_true,↓reduceIte,a,b,t,alpha,beta,g] <;> grind

theorem signedBill (n flags hits d err signedNew cost surv diag : Rat)
    (bits : err = flags+d-2*hits)
    (increase : a*(2*hits-d) ≤ signedNew)
    (localSum : cost+alpha*surv-beta*diag ≤
      (a+t)*n+(b-a)*flags-g*signedNew) :
    cost+alpha*surv-beta*diag ≤ (a+t)*n+(b-a)*err := by
  unfold a b g at *
  grind

theorem step (n err cost surv diag h m : Rat) (pos : 0 ≤ n)
    (predict : err ≤ 1741/10000*n)
    (relax : cost+alpha*surv-beta*diag ≤ (a+t)*n+(b-a)*err+n/10000)
    (charge : diag ≤ h) (live : m+h ≤ surv) :
    cost+alpha*m ≤ alpha*n+(beta-alpha)*h := by
  unfold a b t alpha beta at *
  grind

theorem margin (n k pay : Rat) (pos : 0 ≤ n)
    (predict : k ≤ 174/1000*n)
    (bill : pay ≤ alpha*n+(beta-alpha)*k) :
    1600*pay ≤ 1599*n := by
  unfold alpha beta at *
  grind

/-- Expected total flag changes are controlled by FilterChanges.expected. -/
theorem cutoff (n flips skips : Rat) (hn : 0 ≤ n)
    (budget : a*(1/100000)*flips ≤ n)
    (heavy : 100000000000*skips ≤ flips) :
    skips ≤ n/200000 := by
  unfold a at *
  grind

end LinearMatroid.TicketReplay
