import Std

/-! Rank arithmetic for padding an arbitrary matroid by free
coextensions followed by free extensions. -/
namespace LinearMatroid.ShuffleBarrier

def padded (r k size old extras : Nat) :=
  min (r+k) (min size (old+k+extras))

theorem connectivity (r k x y a b c d : Nat)
    (sub : r ≤ a+b) (left : r+k ≤ x+b+d) (right : r+k ≤ y+a+c)
    (room : r+k+k ≤ x+y) :
    r+k + min k (min x y) ≤ padded r k x a c + padded r k y b d := by
  unfold padded
  omega

theorem recover (r k m a : Nat) (ha : a ≤ r) (hm : a ≤ m) :
    padded r k (k+m) a 0 = k+a := by
  unfold padded
  omega

theorem half (r k a : Nat) : padded r k (r+k) a r = r+k := by
  unfold padded
  omega

/-- In a partition block of length m with s whole packets, the
two labels of each private pair have distance one. -/
theorem charge (m s logm : Nat) (fits : s ≤ m)
    (bits : m ≤ 2^logm) : s^s ≤ 2^(s*logm) := by
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans fits bits) s

end LinearMatroid.ShuffleBarrier

namespace LinearMatroid.ShuffleBarrier

theorem lift_half (r k c : Nat) (even : c+c = k) :
    padded r k (r+c+c) r c = r+k := by
  unfold padded
  omega

theorem prefix_bound (k m a g : Nat) (h : 2*a ≤ m+g) :
    2*(k+a) ≤ k+m+(k+g) := by omega

end LinearMatroid.ShuffleBarrier
