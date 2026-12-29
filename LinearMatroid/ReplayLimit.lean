import LinearMatroid.TicketReplay

/-! Normalised ceiling for the two-rate signed ticket estimate.
All inequalities are rational, with denominators cleared. -/
namespace LinearMatroid.ReplayLimit
set_option maxHeartbeats 1000000

theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

def poly (d : Rat) := 16*d*d-20*d+3
def gap (r d : Rat) := 2*r*r*(1-(r+1)*d) -
    (2*r+1-(r+1)*(r+1)*d)*(1+(r-1)*d)

theorem large (r d : Rat) (lo : 11/5 ≤ r) (dl : 4/23 ≤ d) (dh : d ≤ 1/2)
    (limit : poly d ≤ 0) : gap r d ≤ 0 := by
  let w := (18-9*d)*r*r + (-12*d*d+33*d-18)*r - (2*d-3)*(2*d-3)
  have hw : 0 ≤ w := by
    have hd := Rat.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ 1/2-d by grind)
    have := Rat.mul_nonneg (show 0 ≤ -12*d*d+33*d by grind) (show 0 ≤ r by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1/2-d by grind) (square r)
    have := square (r-2)
    unfold w
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_right limit hw
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ d by grind)
    (show 0 ≤ 2-d by grind)) (Rat.mul_nonneg (square (3*r-9+8*d)) (show 0 ≤ 3*r+1 by grind))
  have eq : 27*gap r d + d*(2-d)*((3*r-9+8*d)*(3*r-9+8*d)*(3*r+1)) =
      poly d * w := by unfold gap poly w; grind
  grind

theorem small (r d : Rat) (lo : 7/8 ≤ r) (hi : r ≤ 11/5) (dl : 4/23 ≤ d) :
    8*r*(r+1)*(1-(r+1)*d) ≤ 7*(2*r+1-(r+1)*(r+1)*d) := by
  have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ d-4/23 by grind)
    (show 0 ≤ 8*r-7 by grind)) (square (r+1))
  have := Rat.mul_nonneg (show 0 ≤ r-1/2 by grind) (square (11/5-r))
  have := square (11/5-r)
  grind


theorem tangent (x y z : Rat) (hx : 1 < 2*x) (trade : 1 ≤ (2*x-1)*(2*y-1)) :
    (z+1)*(z+1) ≤ 2*y+2*z*z*x := by
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 2*x-1 by grind)
  have := square (z*(2*x-1)-1)
  grind

theorem lower (x y m r d : Rat) (hx : 1 < 2*x) (trade : 1 ≤ (2*x-1)*(2*y-1))
    (dl : 4/23 ≤ d) (lo : 11/5 ≤ r) (cap : (r+1)*d ≤ 1)
    (a : (1-(r+1)*d)*x + (r+1)*d ≤ m) (b : (1-d)*x + d*y ≤ m) :
    (r+1)*(1+(r-1)*d) ≤ 2*r*m := by
  have hr : 0 ≤ r := by grind
  by_cases h : r+1 ≤ 2*r*x
  · have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-(r+1)*d by grind)
    have := Rat.mul_le_mul_of_nonneg_left a hr
    grind
  · have coeff : 0 ≤ (r*r+1)*d-1 := by
      have := Rat.mul_nonneg (square r) (show 0 ≤ d-4/23 by grind)
      have := square (r-11/5)
      grind
    have := Rat.mul_nonneg coeff (show 0 ≤ r+1-2*r*x by grind)
    have := Rat.mul_le_mul_of_nonneg_left (tangent x y r hx trade)
      (Rat.mul_nonneg hr (show 0 ≤ d by grind))
    have := Rat.mul_le_mul_of_nonneg_left b hr
    grind

theorem ceiling (x y m r d : Rat) (hx : 1 < 2*x) (xy : x ≤ y)
    (trade : 1 ≤ (2*x-1)*(2*y-1))
    (dl : 4/23 ≤ d) (dh : d ≤ 1/2) (cap : (r+1)*d ≤ 1) (mr : m ≤ r)
    (a : (1-(r+1)*d)*x + (r+1)*d ≤ m) (b : (1-d)*x + d*y ≤ m)
    (budget : m*(2*r+1-(r+1)*(r+1)*d) < r*(r+1)*(1-(r+1)*d)) :
    0 < poly d := by
  have ml : 7/8 ≤ m := by
    have := Rat.mul_nonneg (show 0 ≤ d-4/23 by grind) (show 0 ≤ y-x by grind)
    have := tangent x y (11/5) hx trade
    have := tangent x y 2 hx trade
    grind
  have den : 0 ≤ 2*r+1-(r+1)*(r+1)*d := by
    have := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ r+1 by grind)
    grind
  by_cases lo : 11/5 ≤ r
  · have u := Rat.mul_le_mul_of_nonneg_right (lower x y m r d hx trade dl lo cap a b) den
    have v := Rat.mul_lt_mul_of_pos_right budget (show 0 < 2*r by grind)
    have g : 0 < gap r d := by
      apply Rat.lt_of_mul_lt_mul_right (c := r+1) _ (by grind)
      unfold gap
      grind
    apply Classical.byContradiction; intro h
    have := large r d lo dl dh (by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right ml den
    have := small r d (by grind) (by grind) dl
    grind

/-- At y=0 and y=i, even different ticket rates have to pay
both endpoint bills. An allowance for the slope mismatch cannot
beat the interpolated price. -/
theorem endpoint (i paid c v w z : Rat) (low : i ≤ paid)
    (high : c+i-v*i ≤ paid) (unit : 1+w ≤ v)
    (wp : 0 ≤ w) (eq : z*v = c) :
    z*(1+w) ≤ paid+i*w := by
  by_cases h : z ≤ i
  · have := Rat.mul_le_mul_of_nonneg_right h wp
    grind
  · have := Rat.mul_nonneg (show 0 ≤ z-i by grind) (show 0 ≤ v-1-w by grind)
    grind

/-- A rational parameter choice realises both exact signed slopes.
The margins vanish simultaneously only in the limit. -/
theorem margins (r d a b t beta alpha : Rat)
    (rate : 3*r*a = 2) (big : b = 2/3) (ticket : 2*t = a)
    (price : beta = r+1) (proportional : alpha = beta*t) :
    3*r*(alpha-(a+t+(b-a)*d)) = r-2-2*(r-1)*d ∧
    3*r*(1-(alpha+(beta-alpha)*d)) = 2*r-1-(r+1)*(3*r-1)*d := by
  grind

namespace Witness

def r : Rat := 158449/62500
def a : Rat := 2/(3*r)
def b : Rat := 2/3
def t : Rat := a/2
def alpha : Rat := (r+1)*t
def beta : Rat := r+1
def g : Rat := r-1

theorem rates :
    0 < t ∧ t < a ∧ a < b ∧ b < 1 ∧ alpha = beta*t ∧
    (1+alpha-t)/a-beta = g ∧ (1+alpha-t)/b-beta = -g ∧
    g*a = b-a := by simp only [alpha,beta,t,a,b,g,r]; grind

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
  cases flag <;> simp only [Bool.false_eq_true,↓reduceIte,a,b,t,alpha,beta,g,r] <;> grind

theorem signedBill (n flags hits d err signedNew cost surv diag : Rat)
    (bits : err = flags+d-2*hits)
    (increase : a*(2*hits-d) ≤ signedNew)
    (localSum : cost+alpha*surv-beta*diag ≤
      (a+t)*n+(b-a)*flags-g*signedNew) :
    cost+alpha*surv-beta*diag ≤ (a+t)*n+(b-a)*err := by
  simp only [a,b,g,r] at *
  grind

theorem step (n err cost surv diag h m : Rat) (pos : 0 ≤ n)
    (predict : err ≤ 17430601/100000000*n)
    (relax : cost+alpha*surv-beta*diag ≤ (a+t)*n+(b-a)*err+n/100000000)
    (charge : diag ≤ h) (live : m+h ≤ surv) :
    cost+alpha*m ≤ alpha*n+(beta-alpha)*h := by
  simp only [a,b,t,alpha,beta,r] at *
  grind

theorem margin (n k pay : Rat) (pos : 0 ≤ n)
    (predict : k ≤ 174306/1000000*n)
    (bill : pay ≤ alpha*n+(beta-alpha)*k) :
    5000000*pay ≤ 4999999*n := by
  simp only [alpha,beta,t,a,r] at *
  grind

end Witness
end LinearMatroid.ReplayLimit
