import Std

/-! Fair samples with whole groups. The filter uses predictable weights.
The overflow test uses fixed weights conditional on the first mask. -/
namespace LinearMatroid.CountCaps

inductive Scan : Nat → Nat → Nat → Nat → Prop where
  | done (r) : Scan 0 r 0 0
  | step {d r w x y u v} : Scan d r x y → Scan d (r+w) u v →
      Scan (d+1) (r+w) (2^(d+1)*w+x+u)
        (2^(d+1)*w*w+2*w*(x+u)+y+v)

/-- A head spends w from the remaining budget, a tail spends nothing. -/
theorem moments {d r x y : Nat} (s : Scan d r x y) :
    x ≤ 2^d*(2*r) ∧ y ≤ 2^d*(6*r*r) := by
  induction s with
  | done => simp
  | @step d r w x y u v a b l h =>
    rw [Nat.pow_succ]
    have hx := Nat.mul_le_mul_left (2*w) (Nat.add_le_add l.1 h.1)
    constructor <;> grind

/-- Sum of even powers of a signed sum over all fair tapes. -/
def signed (p : Nat) : List Nat → Int → Int
  | [], z => z^p
  | w :: ws, z => signed p ws (z+w) + signed p ws (z-w)

def sq : List Nat → Int
  | [] => 0
  | w :: ws => (w : Int)^2 + sq ws

theorem fourth (ws : List Nat) (z : Int) :
    signed 4 ws z ≤ (2:Int)^ws.length *
      (z^4 + 6*z^2*sq ws + 3*(sq ws)^2) := by
  induction ws generalizing z with
  | nil => simp [signed,sq]
  | cons w ws ih =>
    rw [signed, List.length_cons, Int.pow_succ, sq]
    have h := Int.add_le_add (ih (z+w)) (ih (z-w))
    have pos : 0 ≤ (2:Int)^ws.length * (w:Int)^4 := by
      exact Int.mul_nonneg (by exact Int.pow_nonneg (by decide))
        (by exact Int.pow_nonneg (by omega))
    grind

/-- Count tapes whose final signed sum is below minus half the mass. -/
def low (k : Int) : List Nat → Int → Int
  | [], z => if 2*z < -k then 1 else 0
  | w :: ws, z => low k ws (z+w) + low k ws (z-w)

theorem markov (ws : List Nat) (k z : Int) (hk : 0 ≤ k) :
    k^4 * low k ws z ≤ 16 * signed 4 ws z := by
  induction ws generalizing z with
  | nil =>
    rw [low, signed]
    split
    · next h =>
      have := Int.mul_self_le_mul_self (Int.mul_nonneg hk hk) (Int.mul_self_le_mul_self hk (show k ≤ -2*z by omega))
      grind
    · have hzz : 0 ≤ z*z := by
        cases Int.le_total 0 z with
        | inl h => exact Int.mul_nonneg h h
        | inr h =>
          have hn : 0 ≤ -z := by omega
          have := Int.mul_nonneg hn hn
          grind
      have := Int.mul_nonneg hzz hzz
      grind
  | cons w ws ih =>
    rw [low, signed, Int.mul_add, Int.mul_add]
    exact Int.add_le_add (ih _) (ih _)

theorem tail (ws : List Nat) (k b : Int) (hk : 0 < k)
    (bound : sq ws ≤ b*k) (pos : 0 ≤ sq ws) :
    k^2 * low k ws 0 ≤ 48*b^2*2^ws.length := by
  have h := markov ws k 0 (by omega)
  have h4 := fourth ws 0
  have hsq := Int.mul_self_le_mul_self pos bound
  have hmul := Int.mul_le_mul_of_nonneg_left hsq
    (show (0:Int) ≤ 2^ws.length from Int.pow_nonneg (by decide))
  apply Int.le_of_mul_le_mul_left _ (show 0 < k^2 from Int.pow_pos hk)
  grind

end LinearMatroid.CountCaps
