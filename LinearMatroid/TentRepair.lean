import Std

/-! A packet cap that rises quickly and falls slowly.
Volumes can be scaled by a common denominator. -/
namespace LinearMatroid.TentRepair

def height (a : Nat) := 5*a + 64
def level (a i : Nat) := min (4*i) (min (4*a) (height a - 1 - i))
def scale (a i : Nat) := 2 ^ (2 ^ level a i : Nat)

theorem descent (a i : Nat) : scale a i ≤ scale a (i+1) ^ 2 := by
  unfold scale
  rw [← Nat.pow_mul, ← Nat.pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  unfold level
  omega

theorem plateau (a j : Nat) (hj : j < 64) :
    scale a (a+j) = 2 ^ (16 ^ a : Nat) := by
  have h : level a (a+j) = 4*a := by unfold level height; omega
  unfold scale
  rw [h, Nat.pow_mul]

theorem finish (a : Nat) : scale a (height a) = 2 := by
  have h : level a (height a) = 0 := by unfold level; omega
  rw [scale,h]

theorem copies (a : Nat) :
    3 ^ height a ≤ 3^64 * (16^a)^2 := by
  rw [height, Nat.pow_add, Nat.mul_comm, Nat.pow_mul, ← Nat.pow_mul 16, Nat.mul_comm a 2,
    Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

def slack (s q : Nat) := 512 * s^2 * q

theorem absorbs (s t q : Nat) (h : s ≤ t^2) :
    5 * slack s q + 2 * (128*s)^2 * q ≤ 128*s * slack t (3*q) := by
  have h' := Nat.mul_le_mul_right q (Nat.mul_le_mul_left s h)
  unfold slack
  rw [Nat.mul_pow, Nat.pow_two s]
  have eq : 128*s*(512*t^2*(3*q)) = (128*512*3)*(s*t^2*q) := by ac_rfl
  rw [eq]
  simp only [Nat.mul_assoc] at *
  omega

theorem step (v w u z s t q : Nat) (hs : 0 < s) (h : s ≤ t^2)
    (hv : v ≤ u + slack s q)
    (hu : 5*u ≤ 128*s*z)
    (hw : 128*s*w ≤ 5*v + 2*(128*s)^2*q) :
    w ≤ z + slack t (3*q) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 128) hs)
  rw [Nat.mul_add]
  have := absorbs s t q h
  omega

theorem volume (a r : Nat) (v u : Nat → Nat) (start : v 0 ≤ u 0)
    (base : ∀ i < height a, 5*u i ≤ 128*scale a i*u (i+1))
    (children : ∀ i < height a, 128*scale a i*v (i+1) ≤
      5*v i + 2*(128*scale a i)^2*(3^i*r))
    (j : Nat) (hj : j ≤ height a) :
    v j ≤ u j + slack (scale a j) (3^j*r) := by
  induction j with
  | zero => exact Nat.le_trans start (Nat.le_add_right _ _)
  | succ i ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact step _ _ _ _ _ _ _ (Nat.pow_pos (by decide)) (descent a i)
      (ih (by omega)) (base i hj) (children i hj)

end LinearMatroid.TentRepair
