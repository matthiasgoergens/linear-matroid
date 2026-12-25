import Std

/-! Local uncrossing for simultaneous exchanges under interval quotas. -/
namespace LinearMatroid.Uncross

/-- A choice from a pair can contribute one unit to a row iff it meets it.
An interval and its complement cannot alternate around the four positions. -/
theorem loads (a b c d : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (ac : a+c = 2 → 1 ≤ b+d) (bd : b+d = 2 → 1 ≤ a+c) :
    max a b + max c d ≤ max a c + max b d ∧
    max a d + max b c ≤ max a c + max b d := by
  omega

/-- At least one smoothing keeps opposite colours on every edge. -/
theorem colours (a b c d : Bool) (ac : a ≠ c) (bd : b ≠ d) :
    (a ≠ b ∧ c ≠ d) ∨ (a ≠ d ∧ b ≠ c) := by
  revert ac bd
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Circular gaps p,q,r,s in order. The potential for a chord is the
product of the sizes of the two circular gaps it determines. -/
theorem decrease (p q r s : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    let old := (p+q)*(r+s) + (q+r)*(s+p)
    p*(q+r+s) + r*(s+p+q) < old ∧
    s*(p+q+r) + q*(r+s+p) < old := by
  dsimp only
  have u := Nat.mul_pos hp hr
  have v := Nat.mul_pos hq hs
  simp only [Nat.mul_add, Nat.mul_comm] at u v ⊢
  omega

/-- At most one comparison per local edge is needed. Count long
disagreements by charging cut crossings. -/
theorem far {n d width k : Nat} (positive : 0 < width)
    (sumBound : k * width ≤ n*d) (size : 96*d ≤ width) :
    96*k ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    96*k*width = 96*(k*width) := Nat.mul_assoc ..
    _ ≤ 96*(n*d) := Nat.mul_le_mul_left _ sumBound
    _ = n*(96*d) := Nat.mul_left_comm ..
    _ ≤ n*width := Nat.mul_le_mul_left _ size

end LinearMatroid.Uncross

namespace LinearMatroid.Uncross

/-- In a tight row, each old entrant forces its own partner. If either
new implication fails the row must pick alternating positions. -/
theorem tight {x y b d : Prop} (xb : x → b) (yd : y → d)
    (noXB : x → b → y ∨ d) (noYD : y → d → x ∨ b) :
    (x → d) ∧ (y → b) := by
  constructor
  · intro h
    exact (noXB h (xb h)).elim yd id
  · intro h
    exact (noYD h (yd h)).elim xb id

end LinearMatroid.Uncross
