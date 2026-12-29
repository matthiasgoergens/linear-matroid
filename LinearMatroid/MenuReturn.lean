import Std

/-! Inverse moments under quarter thinning and the cost of losing a
benchmark forecast in a nested sample. -/
namespace LinearMatroid.MenuReturn

def avg (f : Nat → Rat) : Nat → Nat → Rat
  | 0, z => f z
  | k+1, z => (3*avg f k z + avg f k (z+1))/4

theorem mono {f g : Nat → Rat} (le : ∀ i, f i ≤ g i) (k z : Nat) :
    avg f k z ≤ avg g k z := by
  induction k generalizing z with
  | zero => exact le z
  | succ k ih =>
    have a := ih z
    have b := ih (z+1)
    rw [avg,avg]
    grind

theorem shift (f : Nat → Rat) (k z : Nat) :
    avg (fun i => (i : Rat) * f i) (k+1) z =
      (z : Rat)*avg f (k+1) z + ((k : Rat)+1)*avg f k (z+1)/4 := by
  induction k generalizing z with
  | zero => simp [avg]; grind
  | succ k ih =>
    rw [avg,ih,ih]
    simp only [avg]
    push_cast
    clear ih
    grind

theorem offset (f : Nat → Rat) (k z : Nat) :
    avg (fun i => f (i+1)) k z = avg f k (z+1) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp only [avg,ih]

theorem oneStep (f g : Nat → Rat) (le : ∀ i : Nat, (i : Rat) * f i ≤ g i) (k : Nat) :
    ((k : Rat)+1)*avg (fun i => f (i+1)) k 0 ≤ 4*avg g (k+1) 0 := by
  have a := mono le (k+1) 0
  rw [shift] at a
  rw [offset]
  simp at a
  grind

def first (n : Nat) : Rat := 1/((n : Rat)+1)
def second (n : Nat) : Rat := 1/(((n : Rat)+1)*((n : Rat)+2))

theorem inverse (k : Nat) :
    ((k : Rat)+1)*((k : Rat)+2)*avg second k 0 ≤ 16 := by
  let f := fun i : Nat => if i = 0 then (0 : Rat) else first (i-1)
  let g := fun i : Nat => if i = 0 then (0 : Rat) else second (i-1)
  have a (i : Nat) : (i : Rat) * f i ≤ 1 := by
    cases i with
    | zero => simp; grind
    | succ i =>
      simp [f,first]
      have pos := Rat.natCast_nonneg (a := i)
      have := Rat.div_mul_cancel (a := 1) (b := (i : Rat)+1) (by grind)
      grind
  have b (i : Nat) : (i : Rat) * g i ≤ first i := by
    cases i with
    | zero => simp [first]; grind
    | succ i =>
      simp [g,first,second]
      have pos := Rat.natCast_nonneg (a := i)
      have p : 0 < (i : Rat)+1 := by grind
      have q : 0 < (i : Rat)+2 := by grind
      have u := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (Rat.mul_pos p q))
      have v := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt q)
      rw [show (i : Rat)+1+1 = (i : Rat)+2 by grind]
      apply Rat.le_of_mul_le_mul_right _ q
      grind
  have unit (n z : Nat) : avg (fun _ => 1) n z = 1 := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [avg,ih,ih]; grind
  have u := oneStep f _ a (k+1)
  have v := oneStep g _ b k
  simp only [f,g,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,unit] at u v
  push_cast at u
  have := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ (k : Rat)+2 by
    have := Rat.natCast_nonneg (a := k); grind)
  grind

/-- Charge a missing benchmark either to a fresh discard or to the
loss already incurred at the next sample. All scores are positive. -/
theorem discard (parent child ratio benchmark a : Rat)
    (hr : 0 ≤ ratio) (hc : 0 ≤ child) (hw : 0 ≤ benchmark) (ha : 0 ≤ a)
    (step : a*parent ≤ benchmark ∨ parent ≤ ratio*child) :
    a*parent ≤ benchmark + ratio*(a*child) := by
  have h := Rat.mul_nonneg hr (Rat.mul_nonneg ha hc)
  rcases step with h1|h1
  · grind
  have := Rat.mul_le_mul_of_nonneg_left h1 ha
  grind

/-- Scaled induction on expected excess. The next tolerance is
smaller by 2C and the mean expansion is at most C. -/
theorem propagate (a C w here below : Rat) (hc : 0 < C)
    (step : a*here ≤ w + a*below)
    (transfer : (2*C*a)*below ≤ C*(2*w)) :
    a*here ≤ 2*w := by
  have h : a*below ≤ w := by
    apply Rat.le_of_mul_le_mul_left _ hc
    grind
  grind

theorem cutoff (scores : List Nat) (cap best : Nat)
    (attained : cap ∈ scores) (small : ∀ v ∈ scores, best ≤ v) :
    ∀ v ∈ scores, v = best ↔ v ≤ cap ∧ v = best := by
  have := small _ attained
  intro v _
  omega

end LinearMatroid.MenuReturn
