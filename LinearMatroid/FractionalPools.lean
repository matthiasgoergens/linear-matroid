import LinearMatroid.SeedPool

/-! Rounding a fractional packing. The list contains the probabilities
of all the independent offers incident to one label in one round. -/
namespace LinearMatroid.FractionalPools

def miss : List Rat → Rat
  | [] => 1
  | p :: ps => (1-p)*miss ps

theorem bounds (ps : List Rat) (valid : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 ≤ ps.sum ∧ 0 ≤ miss ps ∧ miss ps ≤ 1 ∧
    1-ps.sum ≤ miss ps ∧ 2*miss ps ≤ 2-2*ps.sum+ps.sum*ps.sum := by
  induction ps with
  | nil => simp [miss]; grind
  | cons p ps ih =>
    obtain ⟨lo,hi⟩ := valid p (by simp)
    obtain ⟨a,b,c,d,e⟩ := ih (by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) b
    have := Rat.mul_nonneg lo b
    have pc := Rat.mul_le_mul_of_nonneg_left c lo
    have pa := Rat.mul_nonneg lo a
    have := Rat.mul_nonneg lo lo
    have := Rat.mul_le_mul_of_nonneg_left d lo
    clear valid ih
    simp only [miss,List.sum_cons]
    refine ⟨by grind, by grind, by grind, by grind, ?_⟩
    grind

theorem roundBound (ps : List Rat) (valid : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (t z l : Rat) (ht : 0 ≤ t) (load : ps.sum = t*z) (cap : z ≤ 1)
    (coef : 2*l = 2*t-t*t) : miss ps ≤ 1-l*z := by
  obtain ⟨a,_,_,_,b⟩ := bounds ps valid
  have cap' := Rat.mul_le_mul_of_nonneg_left cap ht
  have sq := Rat.mul_nonneg a (show 0 ≤ t-ps.sum by grind)
  have eq : 2*l*z = (2*t-t*t)*z := congrArg (· * z) coef
  rw [load] at sq b
  grind

def power (x : Rat) : Nat → Rat
  | 0 => 1
  | k+1 => power x k * x

theorem unitPower (x : Rat) (hx : 0 ≤ x) (ub : x ≤ 1) (k : Nat) :
    0 ≤ power x k ∧ power x k ≤ 1 := by
  induction k with
  | zero => simp [power]; grind
  | succ k ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih.2 hx
    rw [power]
    exact ⟨Rat.mul_nonneg ih.1 hx, by grind⟩

theorem repeatBound (m z l : Rat) (hm : 0 ≤ m) (hz : 0 ≤ z) (cap : z ≤ 1)
    (hl : 0 ≤ l) (le : l ≤ 1) (step : m ≤ 1-l*z) (k : Nat) :
    power m k ≤ 1-(1-power (1-l) k)*z := by
  induction k with
  | zero => simp [power]; grind
  | succ k ih =>
    obtain ⟨lo,hi⟩ := unitPower (1-l) (by grind) (by grind) k
    have a := Rat.mul_le_mul_of_nonneg_right ih hm
    have pos := Rat.mul_nonneg lo hz
    have b := Rat.mul_le_mul_of_nonneg_left step
      (show 0 ≤ 1-(1-power (1-l) k)*z by grind)
    have gap := Rat.mul_nonneg (Rat.mul_nonneg hl hz)
      (Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1-power (1-l) k by grind))
    rw [power,power]
    grind

theorem price (c e h d u x y U V F loss : Rat)
    (positive : 0 ≤ c)
    (budget : U+V ≤ d+u*(x+y-1)+loss)
    (lower : F+c*u*(x+y-1) ≤ c*U+e*V+h*y) :
    F-c*d-c*loss ≤ h*y-(c-e)*V := by
  have := Rat.mul_le_mul_of_nonneg_left budget positive
  grind

end LinearMatroid.FractionalPools
