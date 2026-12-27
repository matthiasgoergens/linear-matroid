import Std

/-! Find a deletion to column degree two. Prices are in [0,1],
tau is the allowed slack. A benchmark may leave two edges per column. -/
namespace LinearMatroid.StarDeletion

/-- A surviving star violates the relaxed constraint. Here s ranges
over (0,1-tau), and p,q,r are the three row prices. -/
theorem rounding (p q r b s tau : Rat)
    (hp : 3*p < s) (hq : 3*q < s) (hr : 3*r < s)
    (hb : b ≤ 1-tau-s) : p+q+r+b < 1-tau := by grind

/-- Normalising the threshold interval adds at most tau per vertex.
z is the removal probability, a the price times its coefficient. -/
theorem price (z a tau : Rat) (small : z ≤ 1) (pos : 0 ≤ tau)
    (cap : z*(1-tau) ≤ a) : z ≤ a+tau := by
  have := Rat.mul_nonneg pos (show 0 ≤ 1-z by grind)
  grind

/-- x is the current pair price, y the benchmark sum. Miss is
one on a benchmark-uncovered edge and zero otherwise. -/
theorem edge (x y miss tau mass : Rat) (active : x ≤ 1-tau)
    (paid : 1 ≤ y+miss) (slack : 0 ≤ tau) (m : 0 ≤ mass) :
    2*tau*mass ≤ 4*(y-x)*mass + 4*miss*mass := by
  have := Rat.mul_nonneg (show 0 ≤ 4*(y-x)+4*miss-2*tau by grind) m
  grind

theorem triple (x y tau : Rat) (active : x ≤ 1-tau) (paid : 1 ≤ y) :
    4*tau ≤ 4*(y-x) := by grind

/-- d=1/tau. The bad edge term is bounded using fresh thinning. -/
theorem charge (d tau size debit bad n : Rat)
    (hd : 0 ≤ d) (inverse : d*tau = 1)
    (load : tau*size ≤ 4*debit+4*bad) (thin : 4*d*bad ≤ tau*n) :
    size ≤ 4*d*debit + tau*n := by
  have := Rat.mul_nonneg hd (show 0 ≤ 4*debit+4*bad-tau*size by grind)
  have hx := congrArg (fun u => u*size) inverse
  grind

def clip (x : Rat) := min 1 (max 0 x)

theorem project (x b : Rat) (lo : 0 ≤ b) (hi : b ≤ 1) :
    (clip x-b)^2 ≤ (x-b)^2 := by
  unfold clip
  by_cases l : x < 0
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ 2*b-x by grind)
    rw [show min 1 (max 0 x) = 0 by grind]
    grind
  by_cases u : 1 < x
  · have := Rat.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ x+1-2*b by grind)
    rw [show min 1 (max 0 x) = 1 by grind]
    grind
  grind

theorem descent (a b h eta d : Rat) (lo : 0 ≤ b) (hi : b ≤ 1)
    (hl : -4*d ≤ h) (hu : h ≤ 4*d) :
    (clip (a-eta*h)-b)^2 + 2*eta*h*(a-b) ≤
      (a-b)^2 + 16*eta^2*d^2 := by
  have := project (a-eta*h) b lo hi
  have sq := Rat.mul_nonneg (show 0 ≤ 4*d-h by grind) (show 0 ≤ 4*d+h by grind)
  have := Rat.mul_nonneg (show 0 ≤ eta*eta by
    by_cases e : 0 ≤ eta
    · exact Rat.mul_nonneg e e
    · have m : 0 ≤ -eta := by grind
      have := Rat.mul_nonneg m m
      grind) sq
  grind

theorem step (cost baseline linear size debit d tau n : Rat)
    (paid : size ≤ 4*d*debit+tau*n)
    (rounded : cost ≤ baseline+linear+tau*n+size) :
    cost-baseline ≤ linear+4*d*debit+2*tau*n := by grind

/-- Scale the update by d, with 1/eta = 4d³. -/
theorem scaled (before after excess dot d n : Rat)
    (roundingCost : d*excess ≤ d*dot+2*n)
    (move : 16*d^6*after+8*d^3*dot ≤ 16*d^6*before+16*d^2*n)
    (pos : 0 < d*d) :
    d*excess ≤ 2*d^4*(before-after)+4*n := by
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos pos (show 0 < d*dot-2*d^4*(before-after)-2*n by grind)
  grind

theorem telescope (potential : Nat → Rat) (best opt d n : Rat) (k : Nat)
    (pay : ∀ i < k, d*(best-opt) ≤
      2*d^4*(potential i-potential (i+1))+4*n) :
    (k : Rat)*(d*(best-opt)-4*n) ≤ 2*d^4*(potential 0-potential k) := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    have h := ih (fun i hi => pay i (by omega))
    have u := pay k (by omega)
    simp only [Rat.natCast_add]
    grind

theorem finish (best opt d n start stop : Rat)
    (h : d^4*(d*(best-opt)-4*n) ≤ 2*d^4*(start-stop))
    (lo : 0 ≤ stop) (hi : start ≤ n) (pos : 0 < d^4) :
    d*(best-opt) ≤ 6*n := by
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos pos (show 0 < d*(best-opt)-4*n-2*(start-stop) by grind)
  grind

theorem margin (rank rows cols spent : Int)
    (bound : rows+cols ≤ spent) :
    rank-spent ≤ 2*(rank-rows) - ((rank-rows)+cols) := by
  omega

end LinearMatroid.StarDeletion
