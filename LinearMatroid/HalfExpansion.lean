import LinearMatroid.SharedPadding

/-! Connectivity of free products. R is the total rank scanned so far.
The two sides have sizes x,y and ranks a,b. The initial free factor
has k labels. Each following balanced factor has deficiency at most d. -/
namespace LinearMatroid.HalfExpansion

structure Inv (k d R x y a b : Nat) : Prop where
  total : x+y+k = 2*R
  left : a < x → x+k ≤ 2*a+d
  right : b < y → y+k ≤ 2*b+d
  cut : a < x → b < y → 2*R + min x y + k ≤ 2*(a+b)+2*d

theorem free (k d x y : Nat) (h : x+y=k) : Inv k d k x y x y := by
  constructor <;> omega

theorem step {k d R x y a b : Nat} (h : Inv k d R x y a b)
    (p u v c f : Nat) (size : u+v = 2*p) (left : u ≤ 2*c+d)
    (right : v ≤ 2*f+d) (span : p ≤ c+f) (room : k+2*p ≤ 2*R+4*d) :
    Inv k d (R+p) (x+u) (y+v) (min (a+u) (R+c)) (min (b+v) (R+f)) := by
  obtain ⟨bal,la,lb,old⟩ := h
  constructor
  · omega
  · omega
  · omega
  · intro l r
    rcases Nat.le_total (a+u) (R+c) with h₁ | h₁ <;>
      rcases Nat.le_total (b+v) (R+f) with h₂ | h₂ <;> omega

/-- Two factors, each partitioned into two bases. The first factor
need not have any expansion at all. -/
theorem double (p x y a b u v c f : Nat) (size : x+y = 2*p)
    (left : x ≤ 2*a) (right : y ≤ 2*b)
    (size' : u+v = 2*p) (left' : u ≤ 2*c) (right' : v ≤ 2*f) :
    4*p + min (x+u) (y+v) ≤ 2*(min (a+u) (p+c) + min (b+v) (p+f)) := by
  omega

theorem finish {k d R x y a b : Nat} (h : Inv k d R x y a b)
    (u v : Nat) (size : u+v=k) (cap : k ≤ R) (pad : 2*d ≤ k) :
    let m := min (x+u) (y+v)
    2*R + m + min m (k-2*d) ≤ 2*(min (a+u) R + min (b+v) R) := by
  obtain ⟨bal,la,lb,old⟩ := h
  dsimp only
  rcases Nat.le_total (a+u) R with h₁ | h₁ <;>
    rcases Nat.le_total (b+v) R with h₂ | h₂ <;> omega

/-- Scan complementary slices of the shared padding construction together. -/
inductive Paired (n : Nat) : List (Nat × Nat) → List (Nat × Nat) → Prop where
  | nil : Paired n [] []
  | cons {xs ys u v c f} (size : u+v = 2*n) (left : u ≤ c+n) (right : v ≤ f+n)
      (span : n ≤ c+f) (next : Paired n xs ys) :
      Paired n ((u,c)::xs) ((v,f)::ys)

open SharedPadding

theorem shared {n k R x y a b : Nat} {xs ys : List (Nat × Nat)}
    (paired : Paired n xs ys) (pad : 2*n ≤ k) (h : Inv k n R x y a b) (cap : k ≤ R)
    (u v : Nat) (size : u+v = k) :
    let m := min (x+(xs.map Prod.fst).sum+u) (y+(ys.map Prod.fst).sum+v)
    let r := R+xs.length*n
    2*r + m + min m (k-2*n) ≤
      2*(min (scan n R a xs+u) r + min (scan n R b ys+v) r) := by
  induction paired generalizing R x y a b with
  | nil =>
    simpa [scan] using finish h u v size cap (by omega)
  | @cons xs ys i j c f sz l r sp _ ih =>
    have h' := step h n i j c f sz (by omega) (by omega) sp (by omega)
    have p := ih h' (by omega)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length n,scan]
    rw [show R+(xs.length*n+n) = R+n+xs.length*n by omega,
        ← Nat.add_assoc x i, ← Nat.add_assoc y j]
    exact p
end LinearMatroid.HalfExpansion

namespace LinearMatroid.HalfExpansion
open ShuffleBarrier

/-- First take the dual, then the original rank-d factor. -/
theorem core (n d x y a b : Nat) (nullity : x ≤ a+d) (rank : d ≤ n) :
    min (x+y) n ≤ min (a+y) (n-d+b) + d := by omega

theorem liftRank (n d k size oldSize a c : Nat)
    (old : min oldSize n ≤ a+d) (count : size ≤ k+oldSize+c) :
    min size (n+k) ≤ padded n k size a c + d := by
  unfold padded
  omega

theorem sparseCut (n d k x y a b c f : Nat)
    (size : x+y = 2*(n+k)) (extra : c+f=k) (pad : n ≤ k+d) (sub : n ≤ a+b)
    (left : n+k ≤ x+b+f) (right : n+k ≤ y+a+c)
    (hx : min x (n+k) ≤ padded n k x a c + d)
    (hy : min y (n+k) ≤ padded n k y b f + d) :
    n+k + max (min k (min x y)) (min x y - d) ≤
      padded n k x a c + padded n k y b f := by
  have := connectivity n k x y a b c f sub left right (by omega)
  unfold padded at *
  omega

/-- With k = n-d, the relative loss is at most d/n. -/
theorem ratio (n d m loss : Nat) (rank : d ≤ n)
    (actual : loss + max (min (n-d) m) (m-d) ≤ m) :
    n * loss ≤ d * m := by
  have hl : loss ≤ d := by omega
  have he : loss = 0 ∨ loss + (n-d) ≤ m := by omega
  rcases he with z|le
  · simp [z]
  have hp := Nat.mul_le_mul_left (n-d) hl
  have hq := Nat.mul_le_mul_left d le
  rw [Nat.mul_add] at hq
  rw [Nat.mul_comm (n-d) d] at hp
  conv => lhs; lhs; rw [show n = d + (n-d) by omega]
  rw [Nat.add_mul]
  omega

theorem split (n d a : Nat) (small : 2*d ≤ n) (bound : n ≤ a+d) :
    padded n (n-d) (n+(n-d)) a (n-d) = n+(n-d) := by
  unfold padded
  omega

theorem median (r x y deficit : Nat) (a : x ≤ r) (b : y ≤ r)
    (cut : r+r ≤ x+y+deficit) : (r-x)+(r-y) ≤ deficit := by omega

end LinearMatroid.HalfExpansion
