import Std

/-! Potential accounting in ADAPTIVE_BALLS.md, from ball cardinalities. -/
namespace LinearMatroid.AdaptiveBalls

theorem mono {x y : Nat} (p : x ≠ 0) (h : x ≤ y) : x.log2 ≤ y.log2 := by
  apply Nat.le_of_not_gt
  intro bad
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show y.log2+1 ≤ x.log2 from bad)
  have u := Nat.log2_self_le p
  have v := Nat.lt_log2_self (n := y)
  omega

theorem growth {x y u v : Nat} (px : x ≠ 0) (py : y ≠ 0)
    (hu : x+y ≤ u) (hv : x+y ≤ v) :
    x.log2 + y.log2 + 1 ≤ u.log2 + v.log2 := by
  have xu := mono px (show x ≤ u by omega)
  have yv := mono py (show y ≤ v by omega)
  by_cases h : x ≤ y
  · have a := mono (show 2*x ≠ 0 by omega) (show 2*x ≤ u by omega)
    rw [Nat.log2_two_mul px] at a
    omega
  · have a := mono (show 2*y ≠ 0 by omega) (show 2*y ≤ v by omega)
    rw [Nat.log2_two_mul py] at a
    omega

abbrev Profile := Nat → Nat

def score (f : Profile) : Nat → Nat
  | 0 => 0
  | i+1 => score f i + (f (i+1)).log2

/-- Both new balls contain the two disjoint old balls one radius smaller. -/
structure Expansion (x y u v : Profile) : Prop where
  posX : ∀ i, x i ≠ 0
  posY : ∀ i, y i ≠ 0
  left : ∀ i, x i + y i ≤ u (i+1)
  right : ∀ i, x i + y i ≤ v (i+1)

theorem telescope {x y u v : Profile} (e : Expansion x y u v) (h : Nat) :
    score x h + score y h + h ≤
    score u h + score v h + (x h).log2 + (y h).log2 := by
  induction h with
  | zero => simp [score]
  | succ i ih =>
    have g := growth (e.posX i) (e.posY i) (e.left i) (e.right i)
    simp only [score]
    omega

theorem charge {x y u v : Profile} (e : Expansion x y u v) (l : Nat)
    (hx : (x (4*l)).log2 ≤ l) (hy : (y (4*l)).log2 ≤ l) :
    score x (4*l) + score y (4*l) + 2*l ≤ score u (4*l) + score v (4*l) := by
  have := telescope e (4*l)
  omega

/-- Disjoint pairs and unmatched vertices in any order. -/
inductive Round (l : Nat) : List Profile → List Profile → Nat → Prop
  | nil : Round l [] [] 0
  | single {x u xs us k} (rest : Round l xs us k)
      (g : score x (4*l) ≤ score u (4*l)) : Round l (x::xs) (u::us) k
  | pair {x y u v xs us k} (rest : Round l xs us k) (e : Expansion x y u v)
      (hx : (x (4*l)).log2 ≤ l) (hy : (y (4*l)).log2 ≤ l) :
      Round l (x::y::xs) (u::v::us) (k+1)

def total (l : Nat) (xs : List Profile) := (xs.map (fun x => score x (4*l))).sum

theorem gain {l k xs us} (r : Round l xs us k) :
    total l xs + 2*l*k ≤ total l us := by
  induction r with
  | nil => simp [total]
  | single _ h ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega
  | pair _ e hx hy ih =>
    have := charge e _ hx hy
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_succ] at *
    omega

inductive Run (l : Nat) : Nat → Nat → Prop
  | start : Run l 0 0
  | step {s k xs us j} (prev : Run l s k)
      (reorder : total l xs = s) (r : Round l xs us j) :
      Run l (total l us) (k+j)

theorem accumulated {l s k} (r : Run l s k) : 2*l*k ≤ s := by
  induction r with
  | start => simp
  | step _ eq rd ih =>
    have := gain rd
    rw [Nat.mul_add]
    omega

theorem budget {l k : Nat} {xs : List Profile} (hl : 0 < l)
    (r : Run l (total l xs) k)
    (cap : ∀ x ∈ xs, ∀ j, (x j).log2 ≤ l) : k ≤ 2*l*xs.length := by
  have one (x : Profile) (h : ∀ j, (x j).log2 ≤ l) (j : Nat) : score x j ≤ j*l := by
    induction j with
    | zero => simp [score]
    | succ j ih =>
      rw [score, Nat.succ_mul]
      exact Nat.add_le_add ih (h _)
  have bound : total l xs ≤ 4*l*l*xs.length := by
    clear r
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have a := one x (cap x (by simp)) (4*l)
      have b := ih (fun y hy => cap y (by simp [hy]))
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*l by omega)
  have eq : 2*l*(2*l*xs.length) = 4*l*l*xs.length := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm 2 l 2]
  rw [eq]
  exact Nat.le_trans (accumulated r) bound

end LinearMatroid.AdaptiveBalls
