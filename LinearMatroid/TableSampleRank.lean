import Std

/-! Local rounding and global minimiser comparison for tree tables. -/
namespace LinearMatroid.TableSampleRank

theorem extend (c : Nat → Int) (p z : Nat)
    (mono : ∀ i j, i ≤ j → c i ≤ c j)
    (unit : ∀ i j, i ≤ j → c j ≤ c i + (j-i : Nat)) :
    c p ≤ c z + (↑(p-z) : Int) := by
  by_cases h : z ≤ p
  · exact unit z p h
  · have := mono p z (by omega)
    omega

/-- Strict submodularity margin on incomparable bit vectors. -/
theorem square (i a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (i+a)*(i+a)+(i+b)*(i+b)+2 ≤ i*i+(i+a+b)*(i+a+b) := by
  have h := Int.mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ a)
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm b a]
  omega

theorem rounded (x y i u ex ey ei eu B L : Int)
    (sub : i+u ≤ x+y) (large : 2*B < L)
    (xlo : -B ≤ ex) (ylo : -B ≤ ey) (ihi : ei ≤ B) (uhi : eu ≤ B) :
    (i+ei)+(u+eu) ≤ (x+ex)+(y+ey)+2*L := by omega

/-- A strictly decreasing perturbation puts every new minimiser
above every old one. Here a,b are old costs at the old and new
states, i,u at their intersection and union. -/
theorem dominates (a b i u db du : Int) (sub : i+u ≤ a+b)
    (old : a ≤ i) (new : b+db ≤ u+du) : db ≤ du := by omega

theorem raises {α : Type} (f h : α → Int) (x y : α)
    (old : ∀ z, f x ≤ f z) (new : ∀ z, f y + h y ≤ f z + h z)
    (bits : ∀ z, h z = 0 ∨ h z = 1) :
    f x < f y + h y ↔ ∀ z, f z = f x → h z = 1 := by
  constructor
  · intro lt z eq
    have := new z
    have := bits z
    omega
  · intro all
    have := old y
    have := bits y
    have := all y
    omega

theorem shrink (n m s h t b r a : Nat)
    (orientation : n ≤ 2*r) (bias : t ≤ h)
    (chunks : 1024*h*m ≤ 6*n)
    (sample : 8*s ≤ n+8*t*m)
    (rank : r ≤ 8*b + 16*h*m)
    (mark : 8*b ≤ a + 7*t*m)
    (valid : a ≤ n) :
    5*(s+(n-a)) ≤ 4*n := by
  have := Nat.mul_le_mul_right m bias
  simp only [Nat.mul_assoc] at *
  omega

end LinearMatroid.TableSampleRank

namespace LinearMatroid.TableSampleRank

def bit (x j : Nat) : Nat := if x < j then 1 else 0

/-- The only unequal transition not forbidden by bit equality
is exactly the neighbour at the free coordinate. -/
theorem edge (l a b j : Nat) (ha : a ≤ l) (hb : b ≤ l) (le : a ≤ b)
    (agree : ∀ i, 1 ≤ i → i ≤ l → i ≠ j → bit a i = bit b i) :
    a = b ∨ (a+1 = j ∧ b = j) := by
  by_cases e : a = b
  · exact Or.inl e
  right
  have f := agree (a+1) (by omega) (by omega)
  have g := agree b (by omega) hb
  unfold bit at *
  split at f <;> split at f <;> split at g <;> split at g <;> omega

theorem right_cost (a b i : Nat) (legal : a = b ∨ (b+1 = i ∧ a = i)) :
    bit b i - bit a i = if b = a then 0 else 1 := by
  unfold bit
  split <;> split <;> split <;> omega

theorem left_cost (a b i : Nat) (legal : a = b ∨ (a = i ∧ b = i+1)) :
    (bit a (i+1) - bit a i : Int) - (bit a (i+1) - bit b (i+1) : Int) =
      if a = i ∧ b = a then 1 else 0 := by
  unfold bit
  split <;> split <;> split <;> split <;> omega

end LinearMatroid.TableSampleRank
