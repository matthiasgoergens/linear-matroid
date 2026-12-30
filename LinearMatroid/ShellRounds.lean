import LinearMatroid.LatticeRounds

/-! A first lift of almost linear size in the number of directions,
with any fixed binary leaf matrix. -/
namespace LinearMatroid.ShellRounds
open LatticeRounds

def inner : List (Int × Int) → Int
  | [] => 0
  | (x,y)::xs => x*y + inner xs

def other : List (Int × Int) → Int
  | [] => 0
  | (_,y)::xs => y*y + other xs

theorem expand (xs : List (Int × Int)) :
    dot xs + other xs = 2 * inner xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    simp only [dot,other,inner]
    grind

/-- The child indices can move in the direction of the translation
when all directions have the same squared length. -/
theorem isolate (xs : List (Int × Int)) (eq : other xs = norm xs)
    (b i j : Int) (pos : 0 < b + j - i) :
    (b+j-i)*inner xs - (j-i)*norm xs ≤ b*norm xs ∧
    ((b+j-i)*inner xs - (j-i)*norm xs = b*norm xs ↔
      ∀ z ∈ xs, z.1 = z.2) := by
  have h := supporting xs
  have e := expand xs
  have w : inner xs ≤ norm xs := by omega
  have g := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt pos)
  have a : (b+j-i)*norm xs - (j-i)*norm xs = b*norm xs := by grind
  constructor
  · omega
  · constructor
    · intro hit
      have m : (b+j-i)*(norm xs - inner xs) = 0 := by rw [Int.mul_sub]; omega
      have := (Int.mul_eq_zero.mp m).resolve_left (by omega)
      exact h.2.mp (by omega)
    · intro all
      have := h.2.mpr all
      rw [show inner xs = norm xs by omega]
      exact a

theorem recover (delta u v : Int) (nz : delta ≠ 0) (e : delta*u = delta*v) : u = v := by
  have h : delta*(u-v) = 0 := by rw [Int.mul_sub,e]; omega
  have := (Int.mul_eq_zero.mp h).resolve_left nz
  omega

/-- Nullity of the flipped optimum in the two local matroids. -/
theorem flipped (x rX r gX d : Nat)
    (bound : gX ≤ rX) (cap : rX ≤ x) (rank : rX ≤ r) (deficit : d = rX - gX) :
    ((r-gX) - (r-rX)) + ((x-gX) - (x-rX)) = 2*d := by omega

theorem budget (x rX r n tL tR qL qR : Nat)
    (dense : x ≤ 2*rX) (half : n = 2*r) (cap : rX ≤ r)
    (left : rX ≤ qL+tL) (right : n-x-(r-rX) ≤ qR+tR) :
    n ≤ 2*(qL+qR+tL+tR) := by omega

/-- Leaf multiplicity beats the combined list and probability budgets.
Here one leaf supplies at least 2^bits possible answers. -/
theorem listBound (bits leaves choices saved labels : Nat)
    (leaf : 2^bits ≤ choices) (slack : labels ≤ bits * leaves + saved) :
    2^labels ≤ choices^leaves * 2^saved := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) slack
  rw [Nat.pow_add,Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left leaf _))

/-- Increasing winners then decreasing losers encode the bit at i
in a single comparison with its successor. -/
def code (n i : Nat) (winner : Bool) := if winner then i else 2*n-i

theorem decode (n i j : Nat) (a b : Bool) (ij : i < j) (bound : j < n) :
    code n i a < code n j b ↔ a = true := by
  cases a <;> cases b <;> simp [code] <;> omega

end LinearMatroid.ShellRounds
