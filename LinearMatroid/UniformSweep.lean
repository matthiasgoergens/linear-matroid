import Std

/-! Synchronising blocks of rank a and corank b in two orders.
The accounting is scaled by the common block size a+b. -/
namespace LinearMatroid.UniformSweep

/-- s labels of the incoming block are already present. The marginal
bound comes from the uniform slice above its own strict prefix. -/
theorem partialBlock (a b s r : Nat) (_hs : s ≤ a+b) (hr : r ≤ a - s) :
    (a+b)*r + min a b * min s (a+b-s) ≤ a*(a+b-s) := by
  by_cases h : s ≤ a
  · have m := Nat.mul_le_mul_left (a+b) hr
    have l := Nat.mul_le_mul (Nat.min_le_right a b) (Nat.min_le_left s (a+b-s))
    have eq : (a+b)*(a-s) + b*s = a*(a+b-s) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_comm b a]
      have := Nat.mul_le_mul_left a h
      have bh := Nat.mul_le_mul_left b h
      rw [Nat.mul_comm b a] at bh
      omega
    omega
  · have : r = 0 := by omega
    rw [this,Nat.mul_zero,Nat.zero_add]
    exact Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.min_le_right _ _)

/-- The defect e pays for the worst Hamming error of choosing the
first a labels. r is full rank, m is minimum rank on a-subsets,
u is rank on the s already present. -/
theorem charge (a r m s u e : Nat) (err : r+a ≤ 2*m+e)
    (cap : m ≤ a) (grow : m ≤ u+(a-s)) : r-u ≤ a-s+e := by omega

theorem approx (a b s d e : Nat) (seen : s ≤ a+b) (bound : d ≤ a-s+e) :
    (a+b)*d + min a b * min s (a+b-s) ≤ a*(a+b-s) + (a+b)*e := by
  have := partialBlock a b s (a-s) seen (Nat.le_refl _)
  have t := Nat.mul_le_mul_left (a+b) bound
  rw [Nat.mul_add] at t
  omega

/-- Indices are union size, union rank, total defect (including
singletons), and accumulated split costs. -/
inductive Sweep (a b : Nat) : Nat → Nat → Nat → Nat → Prop
  | start : Sweep a b 0 0 0 0
  | single {n r w k f d : Nat} (t : Sweep a b n r w k)
      (unit : d ≤ 1) : Sweep a b (n+f) (r+d) (w+1) k
  | block {n r w k s d e : Nat} (t : Sweep a b n r w k)
      (seen : s ≤ a+b) (bound : d ≤ a-s+e) :
      Sweep a b (n+(a+b-s)) (r+d) (w+e) (k + min s (a+b-s))

theorem bill {a b n r w k : Nat} (t : Sweep a b n r w k) :
    (a+b)*r + min a b*k ≤ a*n + (a+b)*w := by
  induction t with
  | start => simp
  | @single n _ _ _ f d _ h ih =>
    have := Nat.mul_le_mul_left (a+b) h
    rw [Nat.mul_add, Nat.mul_add a n, Nat.mul_add (a+b) _ 1]
    simp only [Nat.mul_one] at *
    omega
  | @block n _ _ _ s d e _ h g ih =>
    have := approx a b s d e h g
    rw [Nat.mul_add, Nat.mul_add (min a b), Nat.mul_add a n, Nat.mul_add (a+b) _ e]
    omega

theorem limit {a b n r w k H : Nat} (t : Sweep a b n r w k)
    (rank : a*n ≤ (a+b)*r + H) (paid : (a+b)*w ≤ 2*H) :
    min a b*k ≤ 3*H := by
  have := bill t
  omega

/-- u labels come before the other block, c lie inside, v after. -/
theorem beforeAfter (u c v : Nat) :
    min c (u+v) ≤ min u (c+v) + min (u+c) v := by omega

/-- On their common part the two selections are nested prefixes.
Only the difference in their lengths can cause errors. -/
theorem overlap (a g c i j : Nat) (ij : i ≤ j) (hi : a ≤ i + (g-c))
    (hj : j ≤ a) (cap : j ≤ c) : j-i ≤ min c (g-c) := by omega

/-- For the triple argument the Q and R block indices can repeat.
The X indices, in contrast, are strictly increasing. Equal first
two colours force a strict increase in the third (in one direction). -/
theorem distinguish (q r q' r' i j k i' j' k' : Nat)
    (xq : q ≤ q' → i < i') (xr : r ≤ r' → j < j')
    (qr : q' < q → r' < r → k' < k) :
    (i,j,k) ≠ (i',j',k') := by
  simp only [ne_eq,Prod.mk.injEq]
  omega

/-- A block that is consecutive cannot have an outsider between
its extrema. Mutual feasibility forces the endpoint intervals
of two overlapping, incomparable blocks to cross strictly. -/
theorem crossing (l r s t i x y : Nat)
    (a : l ≤ i) (b : i ≤ r) (c : s ≤ i) (d : i ≤ t)
    (e : l ≤ x) (f : x ≤ r) (g : s ≤ y) (h : y ≤ t)
    (outX : x < s ∨ t < x) (outY : y < l ∨ r < y) :
    (l < s ∧ s ≤ r ∧ r < t) ∨ (s < l ∧ l ≤ t ∧ t < r) := by omega

end LinearMatroid.UniformSweep
