import Std

namespace LinearMatroid.FlushFrontier

def cap (s i : Nat) := s*(i+1)*(i+2)
def credit (i : Nat) := 2*i*i + 10*i + 16

/-- Count each packet arrival at the capacity of its row. Loss is
measured in units of one incoming packet's maximum size. -/
inductive Budget (s : Nat) : Nat → Nat → Nat → Nat → Prop
| stop (i n) : Budget s i n (n * cap s i) 0
| flush {i n f next w x} (full : f * cap s i ≤ n)
    (paired : 2*next = f * cap s i)
    (tail : Budget s (i+1) next w x) :
    Budget s i n (n * cap s i + w) (f + 2*x)

theorem bounds {s i n w x : Nat} (h : Budget s i n w x) :
    s*(i+1)*x ≤ n ∧ w ≤ s*credit i*n := by
  induction h with
  | stop i n =>
    have a : (i+1)*(i+2) ≤ credit i := by unfold credit; grind
    have := Nat.mul_le_mul_left s a
    have := Nat.mul_le_mul_right n this
    unfold cap at *
    grind
  | @flush i n f next w x full paired _ ih =>
    obtain ⟨loss, cost⟩ := ih
    have l := Nat.mul_le_mul_right (i+1) loss
    have r : 2*next ≤ n := by omega
    have u := Nat.mul_le_mul_right (i+2) r
    have t := Nat.mul_le_mul_left (s*credit (i+1)) r
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < i+2 by omega)
      unfold cap at *
      grind
    · unfold cap credit at *
      grind

theorem total {s n w x : Nat} (h : Budget s 0 n w x) :
    s*x ≤ n ∧ w ≤ s*16*n := by simpa [credit] using bounds h

end LinearMatroid.FlushFrontier
