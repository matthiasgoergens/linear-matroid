import Std

/-! Bars 0 through m. Gap j contains two recursive groups SE and NW. -/
namespace LinearMatroid.CrossingPairs

def width (i : Nat) : Int := 4 * (i : Int) + 1
def height (m i : Nat) : Int := 4 * ((m : Int) - i) + 1
def x (j : Nat) : Int := 4 * (j : Int) + 3
def y (m j : Nat) : Int := 4 * ((m : Int) - j) - 1

/-- SE is at (x,-y), NW at (-x,y). These gaps give bar i → SE,
NW → bar i, bar k → NW and SE → bar k. -/
theorem gaps {i j k m : Nat} (a : i ≤ j) (b : j < k) (c : k ≤ m) :
    (width i < x j ∧ 0 < y m j ∧ y m j < height m i) ∧
    (height m k < y m j ∧ 0 < x j ∧ x j < width k) := by
  unfold width height x y
  omega

abbrev Bits := Nat → Bool

def total (v : Bits) : Nat → Bool
  | 0 => v 0
  | m+1 => total v m ^^ v (m+1)

def scan (i : Nat) (se nw : Bits) : Nat → Bool
  | 0 => false
  | m+1 => scan i se nw m ^^ (if m < i then nw m else se m)

theorem step (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ (d ^^ b))) = ((a ^^ c) ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem flip (a b c d e : Bool) (h : (a ^^ c) = (e ^^ d)) (f : Bool) :
    ((a ^^ b) ^^ (c ^^ (f ^^ e))) = (b ^^ (d ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> revert h <;> decide

/-- One coordinate of each bar reconstructed from compressed point
outputs and a single shared parity. -/
theorem reconstruct (i m : Nat) (v se nw : Bits) :
    (total v m ^^ scan i (fun j => se j ^^ v (j+1)) (fun j => nw j ^^ v j) m) =
    (v (min i m) ^^ scan i se nw m) := by
  induction m with
  | zero => simp [total,scan]
  | succ m ih =>
    simp only [total, scan]
    by_cases h : m < i
    · rw [ite_eq_left h, ite_eq_left h, Nat.min_eq_right (by omega : m+1 ≤ i)]
      rw [Nat.min_eq_right (by omega : m ≤ i)] at ih
      exact flip _ _ _ _ _ ih _
    · rw [ite_eq_right h, ite_eq_right h, step, ih, Nat.min_eq_left (by omega : i ≤ m),
        Nat.min_eq_left (by omega : i ≤ m+1)]
      simp

def rank : Nat → Nat
  | 0 => 1
  | h+1 => (2*h+3) * rank h

def size : Nat → Nat
  | 0 => 1
  | h+1 => (2*h+2) * size h + (h+2) * rank h

theorem exactSize (h : Nat) : 3 * size h = (h+3) * rank h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [size, rank, Nat.mul_add, Nat.mul_left_comm 3, ih]
    simp only [← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm h 2]
    omega

theorem loss (h : Nat) :
    6 * (2 * size h + rank h) = (2*h+9) * (2 * rank h) := by
  have e := exactSize h
  rw [Nat.add_mul] at e
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm h 2]
  omega

theorem positive (h : Nat) : 0 < rank h := by
  induction h with
  | zero => decide
  | succ h ih => rw [rank]; exact Nat.mul_pos (by omega) ih

theorem unbounded (C : Nat) :
    ∃ h, C * (2 * rank h) < 2 * size h + rank h := by
  refine ⟨3*C, ?_⟩
  have p := positive (3*C)
  have e := exactSize (3*C)
  rw [Nat.add_mul, Nat.mul_assoc] at e
  rw [Nat.mul_left_comm]
  omega

end LinearMatroid.CrossingPairs
